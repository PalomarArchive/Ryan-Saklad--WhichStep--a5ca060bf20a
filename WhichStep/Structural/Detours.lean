module

public import WhichStep.Structural.Networks

/-! # Which added variables can be ignored

An added variable is a *detour* if some variable that reads it also reads one of
its inputs. The rule "`C` can reach `y`" follows changes arrow by arrow. It ignores
every added variable that is not a detour, blames Suzy, clears Billy and never blames
a bystander. The modified Halpern–Pearl definition does not ignore all these variables.
No rule can ignore one kind of detour as well: if it spares bystanders and also ignores
the detours with some fixed number of inputs and of readers, it does not blame Suzy.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W : κ → Type}

/-! ## Values that travel arrow by arrow -/

/-- The values that can arise when changes travel along any choice of arrows. The
values in `S` are given. A variable outside `X` can also take every value that its
equation gives when each input takes some value that can arise, chosen separately
for each reader. The equations of the variables in `X` are not used. -/
inductive Spread (N : Model U κ W) (u : U) (S : (k : κ) → W k → Prop) (X : κ → Prop) :
    (k : κ) → W k → Prop
  | given (k : κ) (v : W k) (h : S k v) : Spread N u S X k v
  | step (k : κ) (run : ¬ X k) (a : (j : κ) → N.rank j < N.rank k → W j)
      (h : ∀ j hj, Spread N u S X j (a j hj)) : Spread N u S X k (N.eqn u k a)

variable {N : Model U κ W} {u : U} {S : (k : κ) → W k → Prop} {X : κ → Prop}

/-- A value that can arise is given, or an equation gives it. -/
theorem Spread.inv {k : κ} {w : W k} (h : Spread N u S X k w) :
    S k w ∨ (¬ X k ∧ ∃ a : (j : κ) → N.rank j < N.rank k → W j,
      (∀ j hj, Spread N u S X j (a j hj)) ∧ w = N.eqn u k a) := by
  cases h with
  | given _ _ h => exact .inl h
  | step _ run a h => exact .inr ⟨run, a, h, rfl⟩

/-- Let `P` contain every variable that comes before one of its members. Let each
member of `P` either follow its equation, which may be used, or take a value that can
arise. Then all values on `P` can arise. -/
theorem spread_solve (d : Act W) (P : κ → Prop)
    (down : ∀ i j, P i → N.rank j < N.rank i → P j)
    (h : ∀ k, P k → (d k = none ∧ ¬ X k) ∨ Spread N u S X k (N.solve u d k)) :
    ∀ k, P k → Spread N u S X k (N.solve u d k) := by
  have key : ∀ r k, N.rank k = r → P k → Spread N u S X k (N.solve u d k) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hr hp
      rcases h k hp with ⟨free, run⟩ | q
      · rw [N.solve_free free]
        exact .step k run _ (fun j hj => ih _ (hr ▸ hj) j rfl (down k j hp hj))
      · exact q
  exact fun k => key _ k rfl

/-- Actual values can arise if each variable whose equation is not used is given
its actual value. -/
theorem spread_actual (frozen : ∀ k, X k → S k (N.actual u k)) (k : κ) :
    Spread N u S X k (N.actual u k) :=
  spread_solve (fun _ => none) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun k _ => (Classical.em (X k)).symm.imp (fun n => ⟨rfl, n⟩)
      (fun x => .given k _ (frozen k x))) k trivial

/-- If only actual values are given, only actual values can arise. -/
theorem Spread.only_actual (h : ∀ k v, S k v → v = N.actual u k) {k : κ} {w : W k}
    (hw : Spread N u S X k w) : w = N.actual u k := by
  induction hw with
  | given k v s => exact h k v s
  | step k _ a _ ih =>
    rw [actual_eqn]
    congr 1; funext j hj
    exact ih j hj

/-- **Values that can arise survive refinement.** Every value given in `M` is given in
`N`. A variable whose equation is not used in `N` is an old one, its equation is not
used in `M` either, and its actual value is given. Then every value that can arise in
`M` can arise in `N`: give the old variables the same values and let the new ones run. -/
theorem Spread.persists {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {M : Model U ι (fun i => W (e i))} (ref : Refines e N M)
    {S₀ : (i : ι) → W (e i) → Prop} {X₀ : ι → Prop}
    (given : ∀ i v, S₀ i v → S (e i) v) (frozen : ∀ k, X k → S k (N.actual u k))
    (same : ∀ k, X k → ∃ i, X₀ i ∧ e i = k) :
    ∀ i v, Spread M u S₀ X₀ i v → Spread N u S X (e i) v := by
  have key : ∀ r i, N.rank (e i) = r → ∀ v, Spread M u S₀ X₀ i v → Spread N u S X (e i) v := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hr v hv
      rcases hv.inv with g | ⟨run, a, ha, rfl⟩
      · exact .given _ _ (given i v g)
      · let d : Act (fun i => W (e i)) := fun j =>
          if j = i then none
          else if h : M.rank j < M.rank i then some (a j h) else some (M.actual u j)
        have free : d i = none := ite_eq_left rfl
        have before : ∀ j (h : M.rank j < M.rank i), d j = some (a j h) := fun j h =>
          (ite_eq_right (fun q => Nat.lt_irrefl _ (q ▸ h))).trans (dite_eq_left h)
        have after : ∀ j, j ≠ i → ¬ M.rank j < M.rank i → d j = some (M.actual u j) :=
          fun j q h => (ite_eq_right q).trans (dite_eq_right h)
        have val : N.solve u (push e d) (e i) = M.eqn u i a := by
          rw [ref u d _ (push_lifts inj d) i, M.solve_free free]
          congr 1; funext j hj
          exact M.solve_set (before j hj)
        rw [← val]
        apply spread_solve (push e d) (fun k => k = e i ∨ N.rank k < N.rank (e i))
        · rintro k l (rfl | h) hl
          · exact .inr hl
          · exact .inr (Nat.lt_trans hl h)
        · intro k hk
          by_cases t : ∃ j, e j = k
          · obtain ⟨j, rfl⟩ := t
            by_cases q : j = i
            · left
              subst q
              refine ⟨(push_old inj d j).trans free, fun x => run ?_⟩
              obtain ⟨i, hi, r⟩ := same _ x
              exact inj _ _ r ▸ hi
            · right
              have low : N.rank (e j) < N.rank (e i) := hk.resolve_left (fun r => q (inj _ _ r))
              by_cases l : M.rank j < M.rank i
              · rw [N.solve_set ((push_old inj d j).trans (before j l))]
                exact ih _ (hr ▸ low) j rfl _ (ha j l)
              · rw [N.solve_set ((push_old inj d j).trans (after j q l)), ← ref.actual u j]
                exact spread_actual frozen _
          · left
            refine ⟨push_new d (fun j q => t ⟨j, q⟩), fun x => ?_⟩
            obtain ⟨j, _, q⟩ := same k x
            exact t ⟨j, q⟩
        · exact .inl rfl
  exact fun i v => key _ i rfl v

/-! ## Equations depend on what they read -/

/-- Only finitely many variables come before each variable. Without this, an equation can
depend on its inputs without reading any one of them, for instance on whether infinitely
many of them are on. -/
def FiniteBefore (N : Model U κ W) : Prop :=
  ∀ k, ∃ l : List κ, ∀ j, N.rank j < N.rank k → j ∈ l

/-- This holds in every model with finitely many variables. -/
theorem finiteBefore_of_list (N : Model U κ W) (l : List κ) (all : ∀ k, k ∈ l) :
    FiniteBefore N :=
  fun _ => ⟨l, fun j _ => all j⟩

/-- A variable reads only variables of smaller rank. -/
theorem Reads.before {k j : κ} (h : Reads N u k j) : N.rank j < N.rank k := by
  obtain ⟨a, a', same, ne⟩ := h
  refine Classical.byContradiction fun n => ne ?_
  congr 1; funext i hi
  exact same i hi (fun q => n (q ▸ hi))

/-- Changing an input that is not read does not change the value of an equation. -/
theorem eqn_of_not_reads {k j : κ} (h : ¬ Reads N u k j)
    {a a' : (i : κ) → N.rank i < N.rank k → W i}
    (same : ∀ i hi, i ≠ j → a i hi = a' i hi) : N.eqn u k a = N.eqn u k a' :=
  Classical.byContradiction fun ne => h ⟨a, a', same, ne⟩

/-- With finitely many inputs, the value of an equation depends only on the
variables that it reads. -/
theorem eqn_of_reads (fin : FiniteBefore N) {k : κ}
    {a a' : (i : κ) → N.rank i < N.rank k → W i}
    (same : ∀ j hj, Reads N u k j → a j hj = a' j hj) : N.eqn u k a = N.eqn u k a' := by
  have key : ∀ (l : List κ) (a : (i : κ) → N.rank i < N.rank k → W i),
      (∀ j hj, a j hj ≠ a' j hj → j ∈ l ∧ ¬ Reads N u k j) → N.eqn u k a = N.eqn u k a' := by
    intro l
    induction l with
    | nil =>
      intro a h
      congr 1; funext j hj
      exact Classical.byContradiction fun ne => List.not_mem_nil (h j hj ne).1
    | cons i t ih =>
      intro a h
      by_cases r : Reads N u k i
      · refine ih a (fun j hj ne => ⟨?_, (h j hj ne).2⟩)
        exact (List.mem_cons.mp (h j hj ne).1).resolve_left (fun q => (h j hj ne).2 (q ▸ r))
      · have one := eqn_of_not_reads r (a := a)
          (a' := fun j hj => if j = i then a' j hj else a j hj)
          (fun j hj ne => (ite_eq_right ne).symm)
        rw [one]
        apply ih
        intro j hj ne
        have ji : j ≠ i := fun q => ne (ite_eq_left q)
        have ne' : a j hj ≠ a' j hj := fun q => ne ((ite_eq_right ji).trans q)
        exact ⟨(List.mem_cons.mp (h j hj ne').1).resolve_left ji, (h j hj ne').2⟩
  obtain ⟨l, hl⟩ := fin k
  exact key l a (fun j hj ne => ⟨hl j hj, fun r => ne (same j hj r)⟩)

/-! ## Detours -/

/-- `h` is a **detour**: some variable that reads `h` also reads an input of `h`. -/
def Detour (N : Model U κ W) (u : U) (h : κ) : Prop :=
  ∃ k j, Reads N u k h ∧ Reads N u h j ∧ Reads N u k j

/-- **A variable that is not a detour adds no values.** Let `h` be the only new
variable, let no value of `h` be given, and let every other value given in `N` be given
in `M`. Let finitely many variables come before each variable. If `h` is not a detour,
every value of an old variable that can arise in `N` can arise in `M`. A reader of `h`
shares no input with `h`, so one choice of inputs serves both. -/
theorem Spread.descends {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {M : Model U ι (fun i => W (e i))} (ref : Refines e N M) (fin : FiniteBefore N) {h : κ}
    (only : ∀ k, (∃ i, e i = k) ↔ k ≠ h) (nd : ¬ Detour N u h)
    {S₀ : (i : ι) → W (e i) → Prop} {X₀ : ι → Prop}
    (given : ∀ i v, S (e i) v → S₀ i v) (new : ∀ v, ¬ S h v)
    (frozen : ∀ i, X₀ i → S₀ i (M.actual u i)) (same : ∀ i, X₀ i → X (e i)) :
    ∀ i v, Spread N u S X (e i) v → Spread M u S₀ X₀ i v := by
  have key : ∀ r i, N.rank (e i) = r → ∀ v, Spread N u S X (e i) v → Spread M u S₀ X₀ i v := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hr v hv
      rcases hv.inv with g | ⟨run, a, ha, rfl⟩
      · exact .given _ _ (given i v g)
      -- if `h` is read, its value comes from inputs `q` that can arise
      obtain ⟨q, hq⟩ : ∃ q : (l : κ) → N.rank l < N.rank h → W l, ∀ rd : Reads N u (e i) h,
          (∀ l hl, Spread N u S X l (q l hl)) ∧ a h rd.before = N.eqn u h q := by
        by_cases rd : Reads N u (e i) h
        · rcases (ha h rd.before).inv with g | ⟨_, q, hq, eq⟩
          · exact absurd g (new _)
          · exact ⟨q, fun _ => ⟨hq, eq⟩⟩
        · exact ⟨fun l _ => N.actual u l, fun r => absurd r rd⟩
      -- one choice of inputs serves `h` and its reader, because they share none
      let b : (j : ι) → W (e j) := fun j =>
        if r : Reads N u (e i) h ∧ Reads N u h (e j) then q (e j) r.2.before
        else if l : N.rank (e j) < N.rank (e i) then a (e j) l else M.actual u j
      have b₁ : ∀ j (r : Reads N u (e i) h ∧ Reads N u h (e j)), b j = q (e j) r.2.before :=
        fun j r => dite_eq_left r
      have b₂ : ∀ j, ¬ (Reads N u (e i) h ∧ Reads N u h (e j)) →
          ∀ l : N.rank (e j) < N.rank (e i), b j = a (e j) l :=
        fun j r l => (dite_eq_right r).trans (dite_eq_left l)
      have hb : ∀ j, Spread M u S₀ X₀ j (b j) := by
        intro j
        by_cases r : Reads N u (e i) h ∧ Reads N u h (e j)
        · rw [b₁ j r]
          exact ih _ (hr ▸ Nat.lt_trans r.2.before r.1.before) j rfl _ ((hq r.1).1 _ _)
        · by_cases l : N.rank (e j) < N.rank (e i)
          · rw [b₂ j r l]
            exact ih _ (hr ▸ l) j rfl _ (ha _ _)
          · have b₃ : b j = M.actual u j := (dite_eq_right r).trans (dite_eq_right l)
            rw [b₃]
            exact spread_actual frozen j
      let d : Act (fun i => W (e i)) := fun j => if j = i then none else some (b j)
      have free : d i = none := ite_eq_left rfl
      have set : ∀ j, N.rank (e j) < N.rank (e i) → N.solve u (push e d) (e j) = b j :=
        fun j l => N.solve_set ((push_old inj d j).trans
          (ite_eq_right (fun q => Nat.ne_of_lt l (by rw [q]))))
      have run_h : N.solve u (push e d) h = N.eqn u h (fun l _ => N.solve u (push e d) l) :=
        N.solve_free (push_new d (fun j q => (only h).mp ⟨j, q⟩ rfl))
      have val : M.eqn u i (fun j _ => b j) = N.eqn u (e i) a := by
        have one : M.solve u d i = M.eqn u i (fun j _ => b j) := by
          rw [M.solve_free free]
          congr 1; funext j hj
          exact M.solve_set (ite_eq_right (fun q => Nat.ne_of_lt hj (by rw [q])))
        rw [← one, ← ref u d _ (push_lifts inj d) i,
          N.solve_free ((push_old inj d i).trans free)]
        apply eqn_of_reads fin
        intro k hk rk
        by_cases kh : h = k
        · subst kh
          rw [run_h, (hq rk).2]
          apply eqn_of_reads fin
          intro l hl rl
          obtain ⟨j, rfl⟩ := (only l).mpr (fun q => Nat.ne_of_lt hl (by rw [q]))
          rw [set j (Nat.lt_trans hl hk), b₁ j ⟨rk, rl⟩]
        · obtain ⟨j, rfl⟩ := (only k).mpr (Ne.symm kh)
          rw [set j hk, b₂ j (fun r => nd ⟨e i, e j, r.1, r.2, rk⟩) hk]
      rw [← val]
      exact .step i (fun x => run (same i x)) _ (fun j _ => hb j)
  exact fun i v => key _ i rfl v

/-! ## What a group can reach -/

/-- The **possible** values, when the members of the group `C` may take any value.
Each value of a member of `C` is possible, and so is every value that an equation
gives when its inputs take possible values, chosen separately for each reader. -/
def PossibleFrom (N : Model U κ W) (u : U) (C : κ → Prop) : (k : κ) → W k → Prop :=
  Spread N u (fun k _ => C k) (fun _ => False)

/-- A value is possible exactly when it belongs to a member of `C` or an equation gives it
for possible values of the inputs. -/
theorem possibleFrom_iff (N : Model U κ W) (u : U) (C : κ → Prop) (k : κ) (w : W k) :
    PossibleFrom N u C k w ↔ C k ∨ ∃ a : (j : κ) → N.rank j < N.rank k → W j,
      (∀ j hj, PossibleFrom N u C j (a j hj)) ∧ w = N.eqn u k a := by
  constructor
  · exact fun h => h.inv.imp id (fun h => h.2)
  · rintro (h | ⟨a, h, rfl⟩)
    · exact .given _ _ h
    · exact .step _ id a h

/-- The group `C` **can reach** `y`: some possible value of `y` is not its actual one. -/
def CanReach (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ) : Prop :=
  ∃ w, PossibleFrom N u C y w ∧ w ≠ N.actual u y

/-- **Reaching survives refinement.** If `N` refines `M`, a group that can reach `y` in `M`
can reach it in `N`. -/
theorem canReach_persists {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    (N : Model U κ W) (M : Model U ι (fun i => W (e i))) (ref : Refines e N M) (u : U)
    (C : ι → Prop) (y : ι) (h : CanReach M u C y) :
    CanReach N u (fun k => ∃ i, C i ∧ e i = k) (e y) := by
  obtain ⟨w, hw, ne⟩ := h
  refine ⟨w, Spread.persists inj ref (fun i _ c => ⟨i, c, rfl⟩) (fun _ f => f.elim)
    (fun _ f => f.elim) y w hw, ?_⟩
  rw [ref.actual]
  exact ne

/-- **Only detours matter.** Let `N` refine `M` by one variable `h` that is not a
detour in the context `u`, and let finitely many variables come before each variable of
`N`. Then the same groups can reach `y` in both models. -/
theorem only_detours_matter {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    (N : Model U κ W) (M : Model U ι (fun i => W (e i))) (ref : Refines e N M)
    (fin : FiniteBefore N) (u : U) (h : κ) (only : ∀ k, (∃ i, e i = k) ↔ k ≠ h)
    (nd : ¬ Detour N u h) (C : ι → Prop) (y : ι) :
    CanReach N u (fun k => ∃ i, C i ∧ e i = k) (e y) ↔ CanReach M u C y := by
  refine ⟨?_, canReach_persists inj N M ref u C y⟩
  rintro ⟨w, hw, ne⟩
  refine ⟨w, Spread.descends inj ref fin only nd (fun i _ ⟨j, c, q⟩ => inj _ _ q ▸ c)
    (fun _ ⟨i, _, q⟩ => (only h).mp ⟨i, q⟩ rfl) (fun _ f => f.elim) (fun _ f => f) y w hw, ?_⟩
  rw [← ref.actual]
  exact ne

/-- **Every group that passes can reach the outcome**, because all values under the
intervention that shows it are possible. -/
theorem passes_canReach (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ)
    (p : Passes N u (Keeps N u y) C) : CanReach N u C y := by
  obtain ⟨d, b, ne⟩ := p
  refine ⟨N.solve u d y, spread_solve d (fun _ => True) (fun _ _ _ _ => trivial)
    (fun k _ => ?_) y trivial, ne⟩
  rcases b k with c | c | c
  · exact .inr (.given _ _ c)
  · exact .inl ⟨c, id⟩
  · rw [N.solve_set c]
    exact .inr (spread_actual (fun _ f => f.elim) k)

end

/-! ## Bystanders -/

section

variable {U κ : Type} {W : κ → Type}

private theorem block_lt {n r r' p p' : Nat} (h : r < r') (hp : p < n) :
    r * n + p < r' * n + p' := by
  have : (r + 1) * n ≤ r' * n := Nat.mul_le_mul_right n h
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem idxOf_inj {l : List κ} {a b : κ} (ha : a ∈ l) (hb : b ∈ l)
    (h : l.idxOf a = l.idxOf b) : a = b := by
  have h₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have h₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  rw [← h₁, ← h₂]
  simp only [h]

/-- `y` and the variables before it. -/
private abbrev UpTo (N : Model U κ W) (y : κ) := {k // k = y ∨ N.rank k < N.rank y}

private theorem UpTo.down {N : Model U κ W} {y : κ} (k : UpTo N y) {j : κ}
    (h : N.rank j < N.rank k.val) : j = y ∨ N.rank j < N.rank y :=
  .inr (k.property.elim (fun q => q ▸ h) (Nat.lt_trans h))

/-- The part of the model up to `y`, with ties between ranks broken by `p`. -/
private def lineUp (N : Model U κ W) (y : κ) (n : Nat) (p : UpTo N y → Nat)
    (hp : ∀ k, p k < n) : Model U (UpTo N y) (fun k => W k.val) where
  rank k := N.rank k.val * n + p k
  eqn u k a := N.eqn u k.val (fun j hj => a ⟨j, k.down hj⟩ (block_lt hj (hp _)))

private theorem lineUp_solve (N : Model U κ W) (y : κ) (n : Nat) (p : UpTo N y → Nat)
    (hp : ∀ k, p k < n) (u : U) (d : Act W) (k : UpTo N y) :
    (lineUp N y n p hp).solve u (fun k => d k.val) k = N.solve u d k.val := by
  have : (fun k : UpTo N y => N.solve u d k.val) =
      (lineUp N y n p hp).solve u (fun k => d k.val) := by
    apply Model.solve_unique
    intro k
    show N.solve u d k.val = _
    rw [Model.solve]
    rfl
  exact (congrFun this k).symm

/-- **A bystander cannot reach the outcome** if finitely many variables come before each
variable. -/
theorem bystander_cannot_reach {N : Model U κ W} (fin : FiniteBefore N) {u : U} {x y : κ}
    (hb : Bystander N u x y) : ¬ CanReach N u (fun k => k = x) y := by
  rintro ⟨w, hw, off⟩
  apply off
  have hw : Spread N u (fun k _ => k = x) (fun _ => False) y w := hw
  by_cases ne : x = y
  · -- `y` has only one value, because setting it makes no difference
    subst ne
    have := hb (fun k => if q : k = x then some (q ▸ w) else none) (fun _ => none)
      (fun k q => dite_eq_right q)
    rw [N.solve_set (dite_eq_left rfl)] at this
    exact this
  by_cases hx : x = y ∨ N.rank x < N.rank y
  · -- break ties between ranks, so that the result for distinct ranks applies
    obtain ⟨l, hl⟩ := fin y
    have mem : ∀ k : UpTo N y, k.val ∈ y :: l := by
      intro k
      rcases k.property with q | h
      · simp [q]
      · exact List.mem_cons_of_mem _ (hl _ h)
    let p : UpTo N y → Nat := fun k => (y :: l).idxOf k.val
    have hp : ∀ k, p k < (y :: l).length := fun k => List.idxOf_lt_length_of_mem (mem k)
    let N₀ := lineUp N y (y :: l).length p hp
    have total : ∀ i j, N₀.rank i = N₀.rank j → i = j := by
      intro i j h
      have h : N.rank i.val * (y :: l).length + p i = N.rank j.val * (y :: l).length + p j := h
      rcases Nat.lt_trichotomy (N.rank i.val) (N.rank j.val) with r | r | r
      · exact absurd h (Nat.ne_of_lt (block_lt r (hp i)))
      · rw [r] at h
        exact Subtype.ext (idxOf_inj (mem i) (mem j) (Nat.add_left_cancel h))
      · exact absurd h.symm (Nat.ne_of_lt (block_lt r (hp j)))
    have sub : ∀ i j : UpTo N y, i.val = j.val → i = j := fun _ _ => Subtype.ext
    have out : ∀ d : Act (fun k : UpTo N y => W k.val),
        N₀.solve u d ⟨y, .inl rfl⟩ = N.solve u (push Subtype.val d) y := by
      intro d
      have h := lineUp_solve N y (y :: l).length p hp u (push Subtype.val d) ⟨y, .inl rfl⟩
      rw [show (fun k : UpTo N y => push Subtype.val d k.val) = d from
        funext (push_old sub d)] at h
      exact h
    have hb₀ : Bystander N₀ u ⟨x, hx⟩ ⟨y, .inl rfl⟩ := by
      intro d d' same
      rw [out, out]
      apply hb
      intro k kx
      by_cases t : ∃ j : UpTo N y, j.val = k
      · obtain ⟨j, rfl⟩ := t
        rw [push_old sub, push_old sub]
        exact same j (fun q => kx (congrArg Subtype.val q))
      · rw [push_new _ (fun i q => t ⟨i, q⟩), push_new _ (fun i q => t ⟨i, q⟩)]
    have key : ∀ k w, Spread N u (fun k _ => k = x) (fun _ => False) k w →
        ∀ hk : k = y ∨ N.rank k < N.rank y, Possible N₀ u ⟨x, hx⟩ ⟨k, hk⟩ w := by
      intro k w h
      induction h with
      | given k v h =>
        intro hk
        cases h
        exact Possible.self (N := N₀) (x := ⟨x, hx⟩) v
      | step k _ a _ ih =>
        intro hk
        have eq : N.eqn u k a = N₀.eqn u ⟨k, hk⟩ (fun j _ =>
            if h : N.rank j.val < N.rank k then a j.val h else N₀.actual u j) := by
          show _ = N.eqn u k (fun j _ => if h : N.rank j < N.rank k then a j h else _)
          congr 1; funext j hj
          exact (dite_eq_left hj).symm
        rw [eq]
        refine .step _ _ (fun j _ => ?_)
        show Possible N₀ u ⟨x, hx⟩ j
          (if h : N.rank j.val < N.rank k then a j.val h else N₀.actual u j)
        by_cases h : N.rank j.val < N.rank k
        · rw [dite_eq_left h]; exact ih j.val h j.property
        · rw [dite_eq_right h]; exact possible_actual N₀ u _ j
    exact (bystander_possible total (fun q => ne (congrArg Subtype.val q)) hb₀
      (key y w hw (.inl rfl))).trans (lineUp_solve N y _ p hp u (fun _ => none) ⟨y, .inl rfl⟩)
  · -- nothing that comes before `y` is affected
    have key : ∀ k w, Spread N u (fun k _ => k = x) (fun _ => False) k w →
        (k = y ∨ N.rank k < N.rank y) → w = N.actual u k := by
      intro k w h
      induction h with
      | given k v h => intro hk; cases h; exact absurd hk hx
      | step k _ a _ ih =>
        intro hk
        rw [actual_eqn]
        congr 1; funext j hj
        exact ih j hj (.inr (hk.elim (fun q => q ▸ hj) (Nat.lt_trans hj)))
    exact key y w hw (.inl rfl)

end

/-! ## Suzy and Billy -/

section

variable {U : Type}

/-- Suzy's hit is not a detour: it reads only her throw, which nothing else reads. -/
theorem suzyHits_not_detour (u : U) : ¬ Detour (rock (U := U)) u .suzyHits := by
  rintro ⟨k, j, kh, ⟨a, a', same, h⟩, ⟨x, x', same', h'⟩⟩
  have : j = .suzy := Classical.byContradiction fun q => h (same .suzy _ (Ne.symm q))
  subst this
  cases k with
  | suzy => exact h' rfl
  | billy => exact h' rfl
  | suzyHits => exact absurd kh.before (Nat.lt_irrefl _)
  | billyHits =>
    apply h'
    show (x .billy _ && !x .suzyHits _) = (x' .billy _ && !x' .suzyHits _)
    rw [same' .billy (by show 1 < 3; decide) nofun, same' .suzyHits (by show 2 < 3; decide) nofun]
  | shatters =>
    apply h'
    show (x .suzyHits _ || x .billyHits _) = (x' .suzyHits _ || x' .billyHits _)
    rw [same' .suzyHits (by show 2 < 4; decide) nofun,
      same' .billyHits (by show 3 < 4; decide) nofun]

/-- **Suzy can reach the bottle.** -/
theorem suzy_can_reach (u : U) :
    CanReach (rock (U := U)) u (fun k => k = .suzy) .shatters :=
  passes_canReach _ u _ _ ((ac2_iff_passes _ u _ _).mp (suzy_is_cause u).2.1)

/-- **Billy cannot reach the bottle.** Suzy's rock hits whatever he does. -/
theorem billy_cannot_reach (u : U) :
    ¬ CanReach (rock (U := U)) u (fun k => k = .billy) .shatters := by
  have throws : ∀ w, PossibleFrom (rock (U := U)) u (fun k => k = .billy) .suzy w →
      w = true := by
    intro w h
    rcases (possibleFrom_iff (rock (U := U)) u _ _ w).mp h with c | ⟨_, _, q⟩
    · exact absurd c (by decide)
    · exact q
  have hits : ∀ w, PossibleFrom (rock (U := U)) u (fun k => k = .billy) .suzyHits w →
      w = true := by
    intro w h
    rcases (possibleFrom_iff (rock (U := U)) u _ _ w).mp h with c | ⟨a, ha, q⟩
    · exact absurd c (by decide)
    · exact q.trans (throws _ (ha .suzy _))
  have breaks : ∀ w, PossibleFrom (rock (U := U)) u (fun k => k = .billy) .shatters w →
      w = true := by
    intro w h
    rcases (possibleFrom_iff (rock (U := U)) u _ _ w).mp h with c | ⟨a, ha, q⟩
    · exact absurd c (by decide)
    · refine q.trans ?_
      show (a .suzyHits _ || a .billyHits _) = true
      rw [hits _ (ha .suzyHits (by show 2 < 4; decide))]
      rfl
  rintro ⟨w, h, ne⟩
  exact ne ((breaks w h).trans (breaks _ (spread_actual (fun _ f => f.elim) _)).symm)

/-- **A rule can go beyond but-for and ignore every added variable except detours.**
Some rule blames Suzy and not Billy, spares bystanders, and never changes its verdict
when a variable that is not a detour is substituted out. The rule says yes if the
model has finitely many variables and the group can reach the outcome. -/
theorem ignores_all_but_detours :
    ∃ Δ : Rule U Prop, SparesBystanders False Δ ∧
      Ignores Δ (fun N u v => ¬ Detour N u v) ∧
      ∀ u : U, Δ _ _ rock u (fun k => k = .suzy) .shatters ∧
        ¬ Δ _ _ rock u (fun k => k = .billy) .shatters := by
  refine ⟨fun κ _ N u C y => (∃ l : List κ, ∀ k, k ∈ l) ∧ CanReach N u C y, ?_, ?_, ?_⟩
  · intro κ W N u x y _ hb
    apply eq_false
    rintro ⟨⟨l, all⟩, h⟩
    exact bystander_cannot_reach (finiteBefore_of_list N l all) hb h
  · intro ι κ W e inj N M ref u h nd only C y
    apply propext
    constructor
    · rintro ⟨⟨l, all⟩, r⟩
      refine ⟨⟨l.filterMap (fun k => if t : ∃ i, e i = k then some t.choose else none),
        fun i => ?_⟩, (only_detours_matter inj N M ref (finiteBefore_of_list N l all)
          u h only nd C y).mp r⟩
      have t : ∃ j, e j = e i := ⟨i, rfl⟩
      refine List.mem_filterMap.mpr ⟨e i, all _, (dite_eq_left t).trans ?_⟩
      exact congrArg some (inj _ _ t.choose_spec)
    · rintro ⟨⟨l, all⟩, r⟩
      refine ⟨⟨h :: l.map e, fun k => ?_⟩, canReach_persists inj N M ref u C y r⟩
      by_cases q : k = h
      · simp [q]
      · obtain ⟨i, rfl⟩ := (only k).mpr q
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (all i))
  · intro u
    exact ⟨⟨⟨[.suzy, .billy, .suzyHits, .billyHits, .shatters], by intro k; cases k <;> simp⟩,
      suzy_can_reach u⟩, fun h => billy_cannot_reach u h.2⟩

/-! ## The modified definition does not ignore them -/

/-- A single variable is a cause exactly when it passes, because the empty group
never does. -/
theorem single_cause_iff {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) (x y : κ) :
    HPCause N u (Keeps N u y) (fun k => k = x) ↔
      Passes N u (Keeps N u y) (fun k => k = x) := by
  constructor
  · exact fun h => (ac2_iff_passes N u _ _).mp h.2.1
  · refine fun p => ⟨rfl, (ac2_iff_passes N u _ _).mpr p, fun D sub q k hk => ?_⟩
    refine Classical.byContradiction fun n => ?_
    have none_ : ∀ j, ¬ D j := fun j hj => n (by rw [hk, ← sub j hj]; exact hj)
    exact passes_empty N u (Keeps N u y) rfl
      (passes_mono N u _ (fun j hj => none_ j hj) ((ac2_iff_passes N u _ _).mp q))

/-- A boulder falls, a hiker ducks if it does, and she survives. -/
inductive Boulder | falls | ducks | survives
  deriving DecidableEq

/-- The same story with one more variable, which says that the boulder comes near. -/
inductive Boulder₁ | falls | near | ducks | survives
  deriving DecidableEq

def Boulder.new : Boulder → Boulder₁
  | .falls => .falls | .ducks => .ducks | .survives => .survives

/-- The hiker survives if the boulder does not fall or she ducks. -/
def boulder : Model U Boulder (fun _ => Bool) where
  rank | .falls => 0 | .ducks => 1 | .survives => 2
  eqn _ i x := match i with
    | .falls => true
    | .ducks => x .falls (by decide)
    | .survives => !x .falls (by decide) || x .ducks (by decide)

/-- The hiker survives if the boulder does not come near or she ducks. -/
def boulder₁ : Model U Boulder₁ (fun _ => Bool) where
  rank | .falls => 0 | .near => 1 | .ducks => 2 | .survives => 3
  eqn _ i x := match i with
    | .falls => true
    | .near => x .falls (by decide)
    | .ducks => x .falls (by decide)
    | .survives => !x .near (by decide) || x .ducks (by decide)

/-- The second story refines the first. -/
theorem boulder_refines : Refines Boulder.new (boulder₁ (U := U)) boulder := by
  intro u d D ⟨old, new⟩
  have f : (boulder₁ (U := U)).solve u D .falls = (boulder (U := U)).solve u d .falls := by
    rw [Model.solve, Model.solve, show D .falls = d .falls from old .falls]; rfl
  have n : (boulder₁ (U := U)).solve u D .near = (boulder (U := U)).solve u d .falls := by
    rw [Model.solve_free _ (new .near (by intro i; cases i <;> decide)), ← f]; rfl
  have k : (boulder₁ (U := U)).solve u D .ducks = (boulder (U := U)).solve u d .ducks := by
    rw [Model.solve, Model.solve, show D .ducks = d .ducks from old .ducks]
    show (d .ducks).getD ((boulder₁ (U := U)).solve u D .falls) =
      (d .ducks).getD ((boulder (U := U)).solve u d .falls)
    rw [f]
  intro i
  cases i with
  | falls => exact f
  | ducks => exact k
  | survives =>
    show (boulder₁ (U := U)).solve u D .survives = (boulder (U := U)).solve u d .survives
    rw [Model.solve, Model.solve, show D .survives = d .survives from old .survives]
    show (d .survives).getD (!(boulder₁ (U := U)).solve u D .near ||
        (boulder₁ (U := U)).solve u D .ducks) =
      (d .survives).getD (!(boulder (U := U)).solve u d .falls ||
        (boulder (U := U)).solve u d .ducks)
    rw [n, k]

/-- The boulder falls, the hiker ducks and survives. -/
theorem boulder_actual (u : U) (k : Boulder) : (boulder (U := U)).actual u k = true := by
  have f : (boulder (U := U)).solve u (fun _ => none) .falls = true := by
    rw [Model.solve_free _ rfl]; rfl
  have d : (boulder (U := U)).solve u (fun _ => none) .ducks = true := by
    rw [Model.solve_free _ rfl]; exact f
  cases k with
  | falls => exact f
  | ducks => exact d
  | survives =>
    show (boulder (U := U)).solve u (fun _ => none) .survives = true
    rw [Model.solve_free _ rfl]
    show (!(boulder (U := U)).solve u _ .falls || (boulder (U := U)).solve u _ .ducks) = true
    rw [d, Bool.or_true]

/-- The fall is not a cause of the survival in the first model. -/
theorem falls_not_cause (u : U) :
    ¬ HPCause (boulder (U := U)) u (Keeps boulder u .survives) (fun k => k = .falls) := by
  rw [single_cause_iff]
  rintro ⟨d, b, h⟩
  apply h
  show (boulder (U := U)).solve u d .survives = (boulder (U := U)).actual u .survives
  rcases (b .survives).resolve_left (by decide) with c | c
  · rw [boulder_actual, Model.solve_free _ c]
    show (!(boulder (U := U)).solve u d .falls || (boulder (U := U)).solve u d .ducks) = true
    rcases (b .ducks).resolve_left (by decide) with c | c
    · rw [Model.solve_free (boulder (U := U)) (i := .ducks) c]
      show (!(boulder (U := U)).solve u d .falls || (boulder (U := U)).solve u d .falls) = true
      exact Bool.not_or_self _
    · rw [Model.solve_set (boulder (U := U)) (i := .ducks) c, boulder_actual, Bool.or_true]
  · exact Model.solve_set _ c

/-- The fall is a cause of the survival in the second model: hold the new variable at
its actual value and let the boulder stay. -/
theorem falls_cause (u : U) :
    HPCause (boulder₁ (U := U)) u (Keeps boulder₁ u .survives) (fun k => k = .falls) := by
  rw [single_cause_iff]
  have near : (boulder₁ (U := U)).actual u .near = true := by
    unfold Model.actual
    rw [Model.solve_free _ rfl]
    show (boulder₁ (U := U)).solve u _ .falls = true
    rw [Model.solve_free _ rfl]; rfl
  refine ⟨fun k => match k with
    | .falls => some false | .near => some true | _ => none, fun k => ?_, ?_⟩
  · cases k with
    | falls => exact .inl rfl
    | near => right; right; rw [near]
    | ducks => exact .inr (.inl rfl)
    | survives => exact .inr (.inl rfl)
  · show ¬ ((boulder₁ (U := U)).solve u _ .survives = (boulder₁ (U := U)).actual u .survives)
    rw [show (boulder₁ (U := U)).actual u .survives = true from
      (boulder_refines.actual u .survives).trans (boulder_actual u .survives),
      Model.solve_free _ rfl]
    show ¬ ((!(boulder₁ (U := U)).solve u _ .near || (boulder₁ (U := U)).solve u _ .ducks) = true)
    rw [Model.solve_set (boulder₁ (U := U)) (i := .near) (v := true) rfl,
      Model.solve_free (boulder₁ (U := U)) (i := .ducks) rfl]
    show ¬ ((!true || (boulder₁ (U := U)).solve u _ .falls) = true)
    rw [Model.solve_set (boulder₁ (U := U)) (i := .falls) (v := false) rfl]
    decide

end

/-! ## Removing variables one after the other -/

section

variable {U : Type}

/-- A refinement of a refinement is a refinement. -/
private theorem refines_trans {ι κ₁ κ : Type} {W : κ → Type} {f : κ₁ → κ} {e : ι → κ₁}
    (inj : ∀ i j, f i = f j → i = j) {N : Model U κ W} {N₁ : Model U κ₁ (fun k => W (f k))}
    {M : Model U ι (fun i => W (f (e i)))} (h₁ : Refines f N N₁)
    (h₂ : Refines (W := fun k => W (f k)) e N₁ M) : Refines (fun i => f (e i)) N M := by
  intro u d D ⟨old, new⟩ i
  have one := h₁ u (fun k => D (f k)) D
    ⟨fun _ => rfl, fun k hk => new k (fun i q => hk (e i) q)⟩ (e i)
  have two := h₂ u d (fun k => D (f k))
    ⟨old, fun k hk => new (f k) (fun i q => hk i (inj _ _ q))⟩ i
  exact one.trans two

/-- If a model refines two others and the first of these contains the second, then
the first refines the second. -/
private theorem refines_cancel {ι κ₁ κ : Type} {W : κ → Type} {f : κ₁ → κ} {e : ι → κ₁}
    (inj : ∀ i j, f i = f j → i = j) {N : Model U κ W} {N₁ : Model U κ₁ (fun k => W (f k))}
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

variable {κ : Type} {W : κ → Type}

/-- The model without the variable `v`, which is substituted out. -/
noncomputable abbrev without (N : Model U κ W) (v : κ) :
    Model U {k // k ≠ v} (fun k => W k.val) :=
  N.project Subtype.val

private theorem without_inj {v : κ} : ∀ i j : {k // k ≠ v}, i.val = j.val → i = j :=
  fun _ _ => Subtype.ext

private theorem without_range {v : κ} (k : κ) : (∃ i : {k // k ≠ v}, i.val = k) ↔ k ≠ v :=
  ⟨fun ⟨i, q⟩ => q ▸ i.property, fun h => ⟨⟨k, h⟩, rfl⟩⟩

/-- **Arrows after a removal.** If `i` reads `k` once `v` is substituted out, then `i`
read `k` before, or `i` read `v` and `v` read `k`. -/
theorem reads_without (N : Model U κ W) (u : U) (v : κ) {i k : {k // k ≠ v}}
    (h : Reads (without N v) u i k) :
    Reads N u i.val k.val ∨ (Reads N u i.val v ∧ Reads N u v k.val) := by
  obtain ⟨x, x', same, ne⟩ := h
  refine Classical.byContradiction fun no => ne ?_
  have direct : ¬ Reads N u i.val k.val := fun r => no (.inl r)
  -- the intervention that sets the inputs of `i` to `x`
  let D : ((j : {k // k ≠ v}) → N.rank j.val < N.rank i.val → W j.val) → Act W := fun x =>
    push Subtype.val (fun j => if h : N.rank j.val < N.rank i.val then some (x j h) else none)
  have value : ∀ x, (without N v).eqn u i x =
      N.eqn u i.val (fun l _ => N.solve u (D x) l) := fun x =>
    N.solve_free ((push_old without_inj _ i).trans (dite_eq_right (Nat.lt_irrefl _)))
  have set : ∀ x (j : {k // k ≠ v}) (h : N.rank j.val < N.rank i.val),
      N.solve u (D x) j.val = x j h := fun x j h =>
    N.solve_set ((push_old without_inj _ j).trans (dite_eq_left h))
  have run : ∀ x, N.solve u (D x) v = N.eqn u v (fun l _ => N.solve u (D x) l) := fun x =>
    N.solve_free (push_new _ (fun j q => j.property q))
  have agree : ∀ l, N.rank l < N.rank i.val → l ≠ v → l ≠ k.val →
      N.solve u (D x) l = N.solve u (D x') l := fun l hl lv lk =>
    (set x ⟨l, lv⟩ hl).trans ((same ⟨l, lv⟩ hl (fun q => lk (congrArg Subtype.val q))).trans
      (set x' ⟨l, lv⟩ hl).symm)
  rw [value, value]
  by_cases r : Reads N u i.val v
  · have through : ¬ Reads N u v k.val := fun r' => no (.inr ⟨r, r'⟩)
    apply eqn_of_not_reads direct
    intro l hl lk
    by_cases lv : l = v
    · rw [lv, run x, run x']
      apply eqn_of_not_reads through
      intro m hm mk
      exact agree m (Nat.lt_trans hm (lv ▸ hl)) (fun q => Nat.ne_of_lt hm (by rw [q])) mk
    · exact agree l hl lv lk
  · refine (eqn_of_not_reads r (a' := fun l _ =>
      if l = v then N.solve u (D x') l else N.solve u (D x) l) ?_).trans
      (eqn_of_not_reads direct ?_)
    · intro l hl lv
      exact (ite_eq_right lv).symm
    · intro l hl lk
      by_cases lv : l = v
      · exact ite_eq_left lv
      · exact (ite_eq_right lv).trans (agree l hl lv lk)

/-- No variable reads `v`. -/
def Unread (N : Model U κ W) (u : U) (v : κ) : Prop := ∀ k, ¬ Reads N u k v

/-- The model with one more variable that is connected to nothing. -/
private def withLoner (N : Model U κ W) : Model U (Option κ) (fun o => o.elim Unit W) where
  rank o := o.elim 0 N.rank
  eqn u o x := match o, x with
    | none, _ => ()
    | some k, x => N.eqn u k (fun j h => x (some j) h)

/-- The model with the extra variable refines the model without it. -/
private theorem withLoner_refines (N : Model U κ W) :
    Refines (W := fun o : Option κ => o.elim Unit W) some (withLoner N) N := by
  intro u d D ⟨old, _⟩ i
  have : (fun k => (withLoner N).solve u D (some k)) = N.solve u d := by
    apply N.solve_unique
    intro k
    show (withLoner N).solve u D (some k) = _
    rw [Model.solve, old k]
    rfl
  exact congrFun this i

/-- **Names do not matter** to a rule that ignores variables without inputs. If `N`
refines `M` and has no new variable, both get the same verdict: add a variable that
is connected to nothing to `N`, and then leave it out in two ways. -/
private theorem ignores_names {β : Type} {Δ : Rule U β}
    (ig : Ignores Δ (fun N u v => Input N u v)) {ι : Type} (e : ι → κ)
    (inj : ∀ i j, e i = e j → i = j) (onto : ∀ k, ∃ i, e i = k) (N : Model U κ W)
    (M : Model U ι (fun i => W (e i))) (ref : Refines e N M) (u : U) (C : ι → Prop) (y : ι) :
    Δ κ W N u (fun k => ∃ i, C i ∧ e i = k) (e y) = Δ ι _ M u C y := by
  have loner : Input (withLoner N) u none := by
    rintro j ⟨a, a', _, h⟩
    exact h rfl
  have one := ig κ (Option κ) (fun o => o.elim Unit W) some (fun _ _ => Option.some.inj)
    (withLoner N) N (withLoner_refines N) u none loner
    (fun k => ⟨fun ⟨i, q⟩ => q ▸ nofun, fun h => by
      cases k with
      | none => exact absurd rfl h
      | some k => exact ⟨k, rfl⟩⟩)
    (fun k => ∃ i, C i ∧ e i = k) (e y)
  have two := ig ι (Option κ) (fun o => o.elim Unit W) (fun i => some (e i))
    (fun i j q => inj i j (Option.some.inj q)) (withLoner N) M
    (refines_trans (W := fun o : Option κ => o.elim Unit W) (fun _ _ => Option.some.inj)
      (withLoner_refines N) ref) u none loner
    (fun k => ⟨fun ⟨i, q⟩ => q ▸ nofun, fun h => by
      cases k with
      | none => exact absurd rfl h
      | some k => obtain ⟨i, q⟩ := onto k; exact ⟨i, congrArg some q⟩⟩) C y
  have im : (fun k : Option κ => ∃ i, (∃ j, C j ∧ e j = i) ∧ some i = k) =
      fun k => ∃ i, C i ∧ some (e i) = k := by
    funext k; apply propext
    exact ⟨fun ⟨_, ⟨j, c, r⟩, q⟩ => ⟨j, c, r ▸ q⟩, fun ⟨j, c, q⟩ => ⟨_, ⟨j, c, rfl⟩, q⟩⟩
  rw [im] at one
  exact one.symm.trans two

/-- **Many removals.** Let a rule ignore variables without inputs. If `p` holds, let it
also ignore variables that nothing reads. Then it ignores any finite number of
variables of these kinds together. The list `l` contains the new variables. -/
theorem ignores_many {β : Type} {Δ : Rule U β} {p : Prop}
    (ig₁ : Ignores Δ (fun N u v => Input N u v))
    (ig₂ : p → Ignores Δ (fun N u v => Unread N u v)) {ι κ : Type} {W : κ → Type} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) {N : Model U κ W} {M : Model U ι (fun i => W (e i))}
    (ref : Refines e N M) (u : U) (l : List κ) (cover : ∀ k, (∀ i, e i ≠ k) → k ∈ l)
    (kind : ∀ k, (∀ i, e i ≠ k) → Input N u k ∨ (p ∧ Unread N u k)) (C : ι → Prop) (y : ι) :
    Δ κ W N u (fun k => ∃ i, C i ∧ e i = k) (e y) = Δ ι _ M u C y := by
  obtain ⟨n, short⟩ : ∃ n, l.length ≤ n := ⟨_, Nat.le_refl _⟩
  induction n generalizing ι κ with
  | zero =>
    refine ignores_names ig₁ e inj (fun k => Classical.byContradiction fun no => ?_) N M ref u C y
    have := cover k (fun i q => no ⟨i, q⟩)
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp short)] at this
    exact List.not_mem_nil this
  | succ n ih =>
    cases l with
    | nil => exact ih inj ref [] cover kind C y (Nat.zero_le _)
    | cons v l =>
      have short : l.length ≤ n := Nat.le_of_succ_le_succ short
      by_cases new : ∀ i, e i ≠ v
      · -- take out `v` first
        let e₁ : ι → {k // k ≠ v} := fun i => ⟨e i, new i⟩
        have ref₁ : Refines Subtype.val N (without N v) := N.refines_project without_inj
        have one : Δ κ W N u (fun k => ∃ i : {k // k ≠ v}, (∃ j, C j ∧ e₁ j = i) ∧ i.val = k)
            (e y) = Δ _ _ (without N v) u (fun k => ∃ j, C j ∧ e₁ j = k) (e₁ y) := by
          rcases kind v new with h | ⟨hp, h⟩
          · exact ig₁ _ κ W Subtype.val without_inj N _ ref₁ u v h without_range _ (e₁ y)
          · exact ig₂ hp _ κ W Subtype.val without_inj N _ ref₁ u v h without_range _ (e₁ y)
        have im : (fun k => ∃ i : {k // k ≠ v}, (∃ j, C j ∧ e₁ j = i) ∧ i.val = k) =
            fun k => ∃ i, C i ∧ e i = k := by
          funext k; apply propext
          exact ⟨fun ⟨_, ⟨j, c, r⟩, q⟩ => ⟨j, c, (congrArg Subtype.val r).trans q⟩,
            fun ⟨j, c, q⟩ => ⟨_, ⟨j, c, rfl⟩, q⟩⟩
        rw [im] at one
        have back : ∀ k : {k // k ≠ v}, (∀ i, e₁ i ≠ k) → ∀ i, e i ≠ k.val :=
          fun k h i q => h i (Subtype.ext q)
        refine one.trans (ih (e := e₁) (fun i j q => inj i j (congrArg Subtype.val q))
          (refines_cancel without_inj ref₁ ref)
          (l.filterMap (fun k => if h : k ≠ v then some ⟨k, h⟩ else none)) ?_ ?_ C y
          (Nat.le_trans (List.length_filterMap_le _ _) short))
        · intro k h
          have := (List.mem_cons.mp (cover k.val (back k h))).resolve_left k.property
          exact List.mem_filterMap.mpr ⟨k.val, this, dite_eq_left k.property⟩
        · intro k h
          rcases kind k.val (back k h) with h | ⟨hp, h⟩
          · exact .inl (fun j r => (reads_without N u v r).elim (h j.val) (fun r => h v r.1))
          · exact .inr ⟨hp, fun i r =>
              (reads_without N u v r).elim (h i.val) (fun r => h v r.2)⟩
      · -- `v` is an old variable, so the rest of the list is enough
        refine ih inj ref l (fun k h => ?_) kind C y short
        refine (List.mem_cons.mp (cover k h)).resolve_left (fun q => new ?_)
        exact q ▸ h

end

/-! ## No kind of detour can be ignored as well -/

/-- `P` holds of exactly `n` things. -/
def Exactly {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∃ f : Fin n → α, (∀ a b, f a = f b → a = b) ∧ ∀ k, P k ↔ ∃ a, f a = k

/-- The story without Billy's throw, with more detail around Billy's hit. The hit has
`m` further needs, and `n` further variables record it. -/
inductive Fan (m n : Nat)
  | suzy | suzyHits | need (t : Fin m) | billyHits | record (c : Fin n) | shatters

def Rock₁.inFan {m n : Nat} : Rock₁ → Fan m n
  | .suzy => .suzy | .suzyHits => .suzyHits | .billyHits => .billyHits | .shatters => .shatters

/-- Suzy throws, and all further needs are met. Billy hits if Suzy does not and all
needs are met. The bottle shatters if one of them hits. -/
def fan {U : Type} (m n : Nat) : Model U (Fan m n) (fun _ => Bool) where
  rank
    | .suzy => 0 | .suzyHits => 1 | .need _ => 1 | .billyHits => 2 | .record _ => 3 | .shatters => 3
  eqn _ i x := match i with
    | .suzy => true
    | .suzyHits => x .suzy (by show 0 < 1; decide)
    | .need _ => true
    | .billyHits => !x .suzyHits (by show 1 < 2; decide) &&
        decide (∀ t, x (.need t) (by show 1 < 2; decide) = true)
    | .record _ => x .billyHits (by show 2 < 3; decide)
    | .shatters => x .suzyHits (by show 1 < 3; decide) || x .billyHits (by show 2 < 3; decide)

section

variable {U : Type} {m n : Nat}

/-- The needs and the records only add detail to the story without Billy's throw. -/
theorem fan_refines : Refines (Rock₁.inFan (m := m) (n := n)) (fan (U := U) m n) rock₁ := by
  intro u d D ⟨old, new⟩
  have s : (fan (U := U) m n).solve u D .suzy = (rock₁ (U := U)).solve u d .suzy := by
    rw [Model.solve, Model.solve, show D .suzy = d .suzy from old .suzy]; rfl
  have t : ∀ t, (fan (U := U) m n).solve u D (.need t) = true := by
    intro t
    rw [Model.solve_free _ (new (.need t) (by intro i; cases i <;> exact nofun))]; rfl
  have sh : (fan (U := U) m n).solve u D .suzyHits = (rock₁ (U := U)).solve u d .suzyHits := by
    rw [Model.solve, Model.solve, show D .suzyHits = d .suzyHits from old .suzyHits]
    show (d .suzyHits).getD ((fan (U := U) m n).solve u D .suzy) =
      (d .suzyHits).getD ((rock₁ (U := U)).solve u d .suzy)
    rw [s]
  have bh : (fan (U := U) m n).solve u D .billyHits =
      (rock₁ (U := U)).solve u d .billyHits := by
    rw [Model.solve, Model.solve, show D .billyHits = d .billyHits from old .billyHits]
    show (d .billyHits).getD (!(fan (U := U) m n).solve u D .suzyHits &&
        decide (∀ t, (fan (U := U) m n).solve u D (.need t) = true)) =
      (d .billyHits).getD (!(rock₁ (U := U)).solve u d .suzyHits)
    rw [sh, decide_eq_true t, Bool.and_true]
  intro i
  cases i with
  | suzy => exact s
  | suzyHits => exact sh
  | billyHits => exact bh
  | shatters =>
    show (fan (U := U) m n).solve u D .shatters = (rock₁ (U := U)).solve u d .shatters
    rw [Model.solve, Model.solve, show D .shatters = d .shatters from old .shatters]
    show (d .shatters).getD ((fan (U := U) m n).solve u D .suzyHits ||
        (fan (U := U) m n).solve u D .billyHits) =
      (d .shatters).getD ((rock₁ (U := U)).solve u d .suzyHits ||
        (rock₁ (U := U)).solve u d .billyHits)
    rw [sh, bh]

/-- The equation of Billy's hit depends only on Suzy's hit and on the needs. -/
private theorem hit_congr (u : U)
    {a a' : (i : Fan m n) → (fan (U := U) m n).rank i < (fan (U := U) m n).rank .billyHits → Bool}
    (s : ∀ h, a .suzyHits h = a' .suzyHits h) (t : ∀ t h, a (.need t) h = a' (.need t) h) :
    (fan (U := U) m n).eqn u .billyHits a = (fan (U := U) m n).eqn u .billyHits a' := by
  show (!a .suzyHits _ && decide (∀ t, a (.need t) _ = true)) =
    (!a' .suzyHits _ && decide (∀ t, a' (.need t) _ = true))
  rw [s (by show 1 < 2; decide)]
  congr 2
  exact propext ⟨fun h x => (t x _).symm.trans (h x), fun h x => (t x _).trans (h x)⟩

/-- Billy hits if Suzy misses and all needs are met, but not if Suzy hits too. -/
private theorem hit_reads_suzyHits (u : U) :
    Reads (fan (U := U) m n) u .billyHits .suzyHits := by
  let miss : Fan m n → Bool := fun i => match i with | .suzyHits => false | _ => true
  refine ⟨fun i _ => miss i, fun _ _ => true, fun i _ q => ?_, ?_⟩
  · cases i with
    | suzyHits => exact absurd rfl q
    | _ => rfl
  · show (!false && decide (∀ _ : Fin m, true = true)) ≠
      (!true && decide (∀ _ : Fin m, true = true))
    simp

/-- Billy hits if Suzy misses and all needs are met, but not if one need is not met. -/
private theorem hit_reads_need (u : U) (t : Fin m) :
    Reads (fan (U := U) m n) u .billyHits (.need t) := by
  let miss : Fan m n → Bool := fun i => match i with | .suzyHits => false | _ => true
  let lack : Fan m n → Bool := fun i => match i with
    | .suzyHits => false | .need s => decide (s ≠ t) | _ => true
  refine ⟨fun i _ => miss i, fun i _ => lack i, fun i _ q => ?_, ?_⟩
  · cases i with
    | need s => exact (decide_eq_true (show s ≠ t from fun r => q (congrArg Fan.need r))).symm
    | _ => rfl
  · show (!false && decide (∀ _ : Fin m, true = true)) ≠
      (!false && decide (∀ s : Fin m, decide (s ≠ t) = true))
    have : ¬ ∀ s : Fin m, decide (s ≠ t) = true := fun h => of_decide_eq_true (h t) rfl
    rw [decide_eq_false this]
    simp

/-- The bottle and the records read Billy's hit. -/
private theorem reads_hit (u : U) {k : Fan m n}
    (h : k = .shatters ∨ ∃ c, k = .record c) : Reads (fan (U := U) m n) u k .billyHits := by
  let hit : Fan m n → Bool := fun i => match i with | .billyHits => true | _ => false
  have same : ∀ i, i ≠ .billyHits → false = hit i := by
    intro i q
    cases i with
    | billyHits => exact absurd rfl q
    | _ => rfl
  refine ⟨fun _ _ => false, fun i _ => hit i, fun i _ => same i, ?_⟩
  rcases h with rfl | ⟨c, rfl⟩
  · show (false || false) ≠ (false || true)
    decide
  · show false ≠ true
    decide

/-- The bottle reads Suzy's hit. -/
private theorem shatters_reads_suzyHits (u : U) :
    Reads (fan (U := U) m n) u .shatters .suzyHits := by
  let hit : Fan m n → Bool := fun i => match i with | .suzyHits => true | _ => false
  refine ⟨fun _ _ => false, fun i _ => hit i, fun i _ q => ?_, ?_⟩
  · cases i with
    | suzyHits => exact absurd rfl q
    | _ => rfl
  · show (false || false) ≠ (true || false)
    decide

/-- Billy's hit is a detour: the bottle reads it and also reads Suzy's hit. -/
theorem fan_detour (u : U) : Detour (fan (U := U) m n) u .billyHits :=
  ⟨.shatters, .suzyHits, reads_hit u (.inl rfl), hit_reads_suzyHits u, shatters_reads_suzyHits u⟩

/-- Billy's hit has exactly `m + 1` inputs: Suzy's hit and the `m` needs. -/
theorem fan_inputs (u : U) : Exactly (m + 1) (Reads (fan (U := U) m n) u .billyHits) := by
  refine ⟨Fin.cases .suzyHits .need, ?_, fun k => ⟨?_, ?_⟩⟩
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · exact fun _ => rfl
    · exact nofun
    · exact nofun
    · exact fun h => congrArg Fin.succ (Fan.need.inj h)
  · rintro ⟨a, a', same, h⟩
    cases k with
    | suzyHits => exact ⟨0, rfl⟩
    | need t => exact ⟨t.succ, rfl⟩
    | _ => exact absurd (hit_congr u (fun _ => same _ _ nofun) (fun _ _ => same _ _ nofun)) h
  · rintro ⟨a, rfl⟩
    exact Fin.cases (hit_reads_suzyHits u) (hit_reads_need u) a

/-- Billy's hit has exactly `n + 1` readers: the bottle and the `n` records. -/
theorem fan_readers (u : U) :
    Exactly (n + 1) (fun k => Reads (fan (U := U) m n) u k .billyHits) := by
  refine ⟨Fin.cases .shatters .record, ?_, fun k => ⟨?_, ?_⟩⟩
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · exact fun _ => rfl
    · exact nofun
    · exact nofun
    · exact fun h => congrArg Fin.succ (Fan.record.inj h)
  · rintro ⟨a, a', same, h⟩
    cases k with
    | shatters => exact ⟨0, rfl⟩
    | record c => exact ⟨c.succ, rfl⟩
    | suzy => exact absurd rfl h
    | need t => exact absurd rfl h
    | suzyHits => exact absurd (same .suzy _ nofun) h
    | billyHits =>
      exact absurd (hit_congr u (fun _ => same _ _ nofun) (fun _ _ => same _ _ nofun)) h
  · rintro ⟨a, rfl⟩
    exact Fin.cases (reads_hit u (.inl rfl)) (fun c => reads_hit u (.inr ⟨c, rfl⟩)) a

/-- A need has no inputs. -/
theorem need_input (u : U) (t : Fin m) : Input (fan (U := U) m n) u (.need t) := by
  rintro j ⟨a, a', _, h⟩
  exact h rfl

/-- Nothing reads a record. -/
theorem record_unread (u : U) (c : Fin n) : Unread (fan (U := U) m n) u (.record c) := by
  rintro k ⟨a, a', same, h⟩
  apply h
  cases k with
  | suzy => rfl
  | suzyHits => exact same .suzy _ nofun
  | need t => rfl
  | billyHits => exact hit_congr u (fun _ => same _ _ nofun) (fun _ _ => same _ _ nofun)
  | record c' => exact same .billyHits _ nofun
  | shatters =>
    show (a .suzyHits _ || a .billyHits _) = (a' .suzyHits _ || a' .billyHits _)
    rw [same .suzyHits (by show 1 < 3; decide) nofun, same .billyHits (by show 2 < 3; decide) nofun]

end

/-- For a group with one member, the image of the group has one member. -/
private theorem image_single {ι κ : Type} (e : ι → κ) (x : ι) :
    (fun k => ∃ i, i = x ∧ e i = k) = fun k => k = e x := by
  funext k; apply propext
  exact ⟨fun ⟨i, h, q⟩ => by rw [← q, h], fun h => ⟨x, rfl, h.symm⟩⟩

/-- **No kind of detour can be ignored as well.** Let a rule spare bystanders, and let
its verdicts not change when one variable of the following kinds is substituted out: a
variable without inputs, a variable that nothing reads, or a detour with exactly `i`
inputs and exactly `r` readers, for some fixed `i` and `r` that are at least 1. Then the
rule does not blame Suzy. The assumption on variables that nothing reads is used only
for `r > 1`. -/
theorem no_detour_ignored {U β : Type} {zero : β} {i r : Nat} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (Δ : Rule U β) (sp : SparesBystanders zero Δ)
    (ig₁ : Ignores Δ (fun N u v => Input N u v))
    (ig₂ : 1 < r → Ignores Δ (fun N u v => Unread N u v))
    (ig₃ : Ignores Δ (fun N u v => Detour N u v ∧ Exactly i (Reads N u v) ∧
      Exactly r (fun k => Reads N u k v)))
    (u : U) : Δ _ _ (rock (U := U)) u (fun k => k = .suzy) .shatters = zero := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  let l : List (Fan m n) := (List.finRange m).map .need ++ (List.finRange n).map .record
  have extra : ∀ k : Fan m n, k ≠ .suzy → k ≠ .suzyHits → k ≠ .billyHits → k ≠ .shatters →
      k ∈ l ∧ (Input (fan (U := U) m n) u k ∨ (1 < n + 1 ∧ Unread (fan (U := U) m n) u k)) := by
    intro k h₁ h₂ h₃ h₄
    cases k with
    | suzy => exact absurd rfl h₁
    | suzyHits => exact absurd rfl h₂
    | billyHits => exact absurd rfl h₃
    | shatters => exact absurd rfl h₄
    | need t =>
      exact ⟨List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_finRange t))),
        .inl (need_input u t)⟩
    | record c =>
      exact ⟨List.mem_append.mpr (.inr (List.mem_map_of_mem (List.mem_finRange c))),
        .inr ⟨Nat.succ_lt_succ (Nat.zero_lt_of_lt c.isLt), record_unread u c⟩⟩
  have inj : ∀ i j, Rock₁.inFan (m := m) (n := n) i = Rock₁.inFan j → i = j := by
    intro i j h
    cases i <;> cases j <;> first | rfl | exact absurd h nofun
  -- leave out Billy's throw
  have s₁ := ig₁ _ _ _ Rock₁.old (by intro i j; cases i <;> cases j <;> decide) rock rock₁
    rock_refines₁ u .billy (billy_input u)
    (by
      intro k
      constructor
      · rintro ⟨i, rfl⟩; cases i <;> decide
      · intro q
        cases k with
        | suzy => exact ⟨.suzy, rfl⟩
        | billy => exact absurd rfl q
        | suzyHits => exact ⟨.suzyHits, rfl⟩
        | billyHits => exact ⟨.billyHits, rfl⟩
        | shatters => exact ⟨.shatters, rfl⟩)
    (fun k => k = .suzy) .shatters
  -- add the needs and the records
  have s₂ := ignores_many ig₁ ig₂ inj (fan_refines (U := U) (m := m) (n := n)) u l
    (fun k h => (extra k (h .suzy).symm (h .suzyHits).symm (h .billyHits).symm
      (h .shatters).symm).1)
    (fun k h => (extra k (h .suzy).symm (h .suzyHits).symm (h .billyHits).symm
      (h .shatters).symm).2)
    (fun k => k = .suzy) .shatters
  -- substitute Billy's hit out
  have ref₃ := (fan (U := U) m n).refines_project (without_inj (v := Fan.billyHits))
  have s₃ := ig₃ _ _ _ Subtype.val without_inj (fan m n) (without (fan m n) .billyHits) ref₃ u
    .billyHits ⟨fan_detour u, fan_inputs u, fan_readers u⟩ without_range
    (fun k => k = ⟨.suzy, nofun⟩) ⟨.shatters, nofun⟩
  -- leave the needs and the records out again
  let e : Rock₂ → {k : Fan m n // k ≠ .billyHits} := fun i =>
    ⟨Rock₁.inFan (Rock₂.old i), by cases i <;> exact nofun⟩
  have out : ∀ k, (∀ i, e i ≠ k) → k.val ∈ l ∧ (Input (fan (U := U) m n) u k.val ∨
      (1 < n + 1 ∧ Unread (fan (U := U) m n) u k.val)) := fun k h =>
    extra k.val (fun q => h .suzy (Subtype.ext q.symm)) (fun q => h .suzyHits (Subtype.ext q.symm))
      k.property (fun q => h .shatters (Subtype.ext q.symm))
  let l' : List {k : Fan m n // k ≠ .billyHits} :=
    l.filterMap (fun k => if h : k ≠ .billyHits then some ⟨k, h⟩ else none)
  have s₄ := ignores_many ig₁ ig₂ (e := e)
    (by intro i j; cases i <;> cases j <;> first | exact fun _ => rfl | exact nofun)
    (refines_cancel without_inj ref₃ (refines_trans inj fan_refines rock₁_refines₂)) u l'
    (fun k h => List.mem_filterMap.mpr ⟨k.val, (out k h).1, dite_eq_left k.property⟩)
    (fun k h => (out k h).2.imp
      (fun h j r => (reads_without _ u _ r).elim (h j.val) (fun r => h _ r.1))
      (fun ⟨hp, h⟩ => ⟨hp, fun i r => (reads_without _ u _ r).elim (h i.val) (fun r => h _ r.2)⟩))
    (fun k => k = .suzy) .shatters
  -- the bottle breaks whatever Suzy does
  have s₅ := sp _ _ rock₂ u .suzy .shatters (by decide) (suzy_bystander₂ u)
  rw [image_single] at s₁ s₂ s₃ s₄
  exact s₁.trans (s₂.symm.trans (s₃.trans (s₄.trans s₅)))

end WhichStep.Structural
