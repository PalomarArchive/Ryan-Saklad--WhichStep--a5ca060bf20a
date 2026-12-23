module

public import WhichStep.Structural.Court

/-! # Normality: variables that are bound to their equations

Halpern's definition can also look at an ordering that says which states are normal. A state
can show that a group is a cause only if it is at least as normal as the actual state. This file
adds such a condition to the modified version (`NormalPasses`, `NormalCause`).

A variable is *bound* to its equation if every state in which it violates the equation counts as
abnormal (`AllObey`). This is a decision, made in advance, about which variables may be held.

* Suppose that a refinement leaves the normality of old states as it was, and that all new
  variables are bound. Then a group passes in the refinement if and only if its old members pass
  in the old model (`normalPasses_iff`), and both models have the same causes
  (`normalCause_iff`). If every old state is normal, then an old group passes if and only if it
  passes in the old model in the modified version (`normal_iff_old`).
* The verdict depends on what was noticed first (`normal_depends_on_order`). The full log of
  the lamp refines both descriptions. Start with the first description, and bind the two
  variables that the log adds to it. Then the only cause of the light is the switch `a`. Start
  with the second description, and for the same log the only cause is `b`.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## The definition -/

section

variable {U κ : Type} {W : κ → Type}

/-- The group `C` **passes in a normal state**. Changing members of `C` can change `y` while
other variables are held at their actual values, and the resulting state is normal. Here
`normal s` says that the state `s` is at least as normal as the actual one. -/
def NormalPasses (N : Model U κ W) (u : U) (normal : ((k : κ) → W k) → Prop) (C : κ → Prop)
    (y : κ) : Prop :=
  ∃ d, Budget N u C d ∧ normal (N.solve u d) ∧ N.solve u d y ≠ N.actual u y

/-- A **cause in normal states** is a group without `y` that passes in a normal state and has no
proper subgroup that does. -/
def NormalCause (N : Model U κ W) (u : U) (normal : ((k : κ) → W k) → Prop) (C : κ → Prop)
    (y : κ) : Prop :=
  ¬ C y ∧ NormalPasses N u normal C y ∧
    ∀ D : κ → Prop, (∀ k, D k → C k) → NormalPasses N u normal D y → ∀ k, C k → D k

/-- In the state `s` the variable `k` **obeys** its equation. -/
def Obeys (N : Model U κ W) (u : U) (s : (k : κ) → W k) (k : κ) : Prop :=
  s k = N.eqn u k (fun j _ => s j)

/-- All variables in `B` obey their equations in the state `s`. If exactly the variables in `B`
are **bound** to their equations, then these are the normal states. -/
def AllObey (N : Model U κ W) (u : U) (B : κ → Prop) (s : (k : κ) → W k) : Prop :=
  ∀ k, B k → Obeys N u s k

variable {N : Model U κ W} {u : U} {C : κ → Prop} {y : κ}

/-- If all states are normal, then this is the modified version. -/
theorem normalPasses_all :
    NormalPasses N u (fun _ => True) C y ↔ Passes N u (Keeps N u y) C :=
  ⟨fun ⟨d, b, _, ne⟩ => ⟨d, b, ne⟩, fun ⟨d, b, ne⟩ => ⟨d, b, trivial, ne⟩⟩

/-- If all states are normal, then the causes are those of the modified version. -/
theorem normalCause_all :
    NormalCause N u (fun _ => True) C y ↔ Version.modified.Cause N u C y :=
  and_congr Iff.rfl (and_congr normalPasses_all (forall_congr' fun _ =>
    imp_congr Iff.rfl (imp_congr normalPasses_all Iff.rfl)))

/-- An intervention may set a variable to the value that its equation gives anyway. Leaving
out such a setting changes nothing. -/
theorem solve_drop {d d' : Act W}
    (same : ∀ k, d' k = d k ∨ (d' k = none ∧ Obeys N u (N.solve u d) k)) :
    N.solve u d' = N.solve u d := by
  refine (N.solve_unique u d' (N.solve u d) fun k => ?_).symm
  rcases same k with h | ⟨h, obeys⟩
  · rw [h, Model.solve]
  · rw [h]
    exact obeys

end

/-! ## Bound new variables make no difference -/

section

variable {U ι κ : Type} {W : κ → Type} {e : ι → κ} {N : Model U κ W}
  {M : Model U ι (fun i => W (e i))}

/-- **Normality in a refinement whose new variables are bound.** A state of `N` is normal if all
new variables obey their equations in it, and the old variables form a normal state. -/
def NormalAfter (e : ι → κ) (N : Model U κ W) (u : U) (normal : ((i : ι) → W (e i)) → Prop)
    (s : (k : κ) → W k) : Prop :=
  (∀ k, (∀ i, e i ≠ k) → Obeys N u s k) ∧ normal (fun i => s (e i))

/-- **Bound new variables make no difference.** Let `N` refine `M`, let all new variables be bound
to their equations, and let the old variables decide otherwise which states are normal. Then a
group passes in `N` if and only if its old members pass in `M`. -/
theorem normalPasses_iff (inj : ∀ i j, e i = e j → i = j) (ref : Refines e N M) (u : U)
    (normal : ((i : ι) → W (e i)) → Prop) (G : κ → Prop) (y : ι) :
    NormalPasses N u (NormalAfter e N u normal) G (e y) ↔
      NormalPasses M u normal (fun i => G (e i)) y := by
  constructor
  · rintro ⟨d, b, ⟨obey, nor⟩, ne⟩
    -- leave out the settings of the new variables
    let D : Act W := fun k => if ∃ i, e i = k then d k else none
    have drop : N.solve u D = N.solve u d := solve_drop fun k => by
      by_cases t : ∃ i, e i = k
      · exact .inl (ite_eq_left t)
      · exact .inr ⟨ite_eq_right t, obey k fun i q => t ⟨i, q⟩⟩
    have lift : Lifts e (fun i => d (e i)) D :=
      ⟨fun i => ite_eq_left ⟨i, rfl⟩, fun k h => ite_eq_right fun ⟨i, q⟩ => h i q⟩
    have same : (fun i => N.solve u d (e i)) = M.solve u fun i => d (e i) := by
      funext i
      rw [← drop]
      exact ref u _ D lift i
    refine ⟨fun i => d (e i), fun i => ?_, same ▸ nor, ?_⟩
    · rw [← ref.actual]
      exact b (e i)
    · rw [← congrFun same y, ← ref.actual]
      exact ne
  · rintro ⟨d, b, nor, ne⟩
    have same : (fun i => N.solve u (push e d) (e i)) = M.solve u d :=
      funext (ref u d _ (push_lifts inj d))
    refine ⟨push e d, fun k => ?_, ⟨fun k h => N.solve_free (push_new d h), ?_⟩, ?_⟩
    · by_cases t : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := t
        rw [push_old inj, ref.actual]
        exact b i
      · exact .inr (.inl (push_new d fun i q => t ⟨i, q⟩))
    · rw [same]
      exact nor
    · rw [show N.solve u (push e d) (e y) = _ from congrFun same y, ref.actual]
      exact ne

/-- **The causes stay the same.** Let `N` refine `M`, and let all new variables be bound to
their equations. Then the causes of an old variable in `N` are those in `M`. In particular, no
cause has a new member. -/
theorem normalCause_iff (inj : ∀ i j, e i = e j → i = j) (ref : Refines e N M) (u : U)
    (normal : ((i : ι) → W (e i)) → Prop) (G : κ → Prop) (y : ι) :
    NormalCause N u (NormalAfter e N u normal) G (e y) ↔
      ∃ C, NormalCause M u normal C y ∧ G = fun k => ∃ i, C i ∧ e i = k := by
  have back : ∀ C : ι → Prop, (fun i => ∃ j, C j ∧ e j = e i) = C := fun C => by
    funext i
    exact propext ⟨fun ⟨j, hj, q⟩ => inj _ _ q ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  have image : ∀ C : ι → Prop, NormalPasses N u (NormalAfter e N u normal)
      (fun k => ∃ i, C i ∧ e i = k) (e y) ↔ NormalPasses M u normal C y := fun C => by
    rw [normalPasses_iff inj ref, back]
  constructor
  · rintro ⟨hy, p, least⟩
    have p := (normalPasses_iff inj ref u normal G y).mp p
    have all : ∀ {C : ι → Prop}, (∀ i, C i → G (e i)) → NormalPasses M u normal C y →
        ∀ k, G k → ∃ i, C i ∧ e i = k := fun sub q =>
      least _ (fun k ⟨i, hi, r⟩ => r ▸ sub i hi) ((image _).mpr q)
    refine ⟨fun i => G (e i), ⟨hy, p, fun D sub q i hi => ?_⟩, ?_⟩
    · obtain ⟨j, hj, r⟩ := all sub q (e i) hi
      exact inj _ _ r ▸ hj
    · funext k
      exact propext ⟨all (fun _ h => h) p k, fun ⟨i, hi, q⟩ => q ▸ hi⟩
  · rintro ⟨C, ⟨hy, p, least⟩, rfl⟩
    refine ⟨fun ⟨i, hi, q⟩ => hy (inj _ _ q ▸ hi), (image C).mpr p, ?_⟩
    rintro D sub q k ⟨i, hi, rfl⟩
    refine least (fun i => D (e i)) (fun j hj => ?_)
      ((normalPasses_iff inj ref u normal D y).mp q) i hi
    obtain ⟨m, hm, r⟩ := sub _ hj
    exact inj _ _ r ▸ hm

/-- If exactly the new variables are bound, and every state of the old model is normal, then the
two ways to say which states are normal agree. -/
theorem allObey_new (N : Model U κ W) (u : U) :
    AllObey N u (fun k => ∀ i, e i ≠ k) = NormalAfter e N u fun _ => True :=
  funext fun _ => propext ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

/-- **An old group passes exactly if it passed before.** Let `N` refine `M`, and let exactly the
new variables be bound to their equations. Then a group of old variables passes in `N` if and
only if it passes in `M` in the modified version. -/
theorem normal_iff_old (inj : ∀ i j, e i = e j → i = j) (ref : Refines e N M) (u : U)
    (C : ι → Prop) (y : ι) :
    NormalPasses N u (AllObey N u fun k => ∀ i, e i ≠ k) (fun k => ∃ i, C i ∧ e i = k) (e y) ↔
      Passes M u (Keeps M u y) C := by
  have back : (fun i => ∃ j, C j ∧ e j = e i) = C := by
    funext i
    exact propext ⟨fun ⟨j, hj, q⟩ => inj _ _ q ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  rw [allObey_new, normalPasses_iff inj ref, back, normalPasses_all]

/-- **Where all new variables obey their equations, the old variables have their old
equations.** Let `N` refine `M`, and let every new variable obey its equation in the state `s`.
Then the equation of an old variable gives the same value in `N` as in `M`. -/
theorem Refines.eqn_of_obeys (inj : ∀ i j, e i = e j → i = j) (ref : Refines e N M) (u : U)
    {s : (k : κ) → W k} (new : ∀ k, (∀ i, e i ≠ k) → Obeys N u s k) (i : ι) :
    N.eqn u (e i) (fun k _ => s k) = M.eqn u i (fun j _ => s (e j)) := by
  -- set all old variables except `i` to their values in `s`
  let d : Act (fun i => W (e i)) := fun j => if j = i then none else some (s (e j))
  have low : ∀ r k, N.rank k = r → r < N.rank (e i) → N.solve u (push e d) k = s k := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hk l
      by_cases t : ∃ j, e j = k
      · obtain ⟨j, rfl⟩ := t
        have ne : j ≠ i := fun q => by
          rw [q] at hk
          exact Nat.lt_irrefl _ (hk ▸ l)
        exact N.solve_set ((push_old inj d j).trans (ite_eq_right ne))
      · have t : ∀ j, e j ≠ k := fun j q => t ⟨j, q⟩
        rw [N.solve_free (push_new d t), show s k = _ from new k t]
        congr 1
        funext j hj
        exact ih _ (hk ▸ hj) j rfl (Nat.lt_trans (hk ▸ hj) l)
  rw [M.eqn_eq_solve, ← ref u d _ (push_lifts inj d) i,
    N.solve_free ((push_old inj d i).trans (ite_eq_left rfl))]
  congr 1
  funext k hk
  exact (low _ k rfl hk).symm

end

/-! ## The order in which variables are added decides -/

section

variable {U : Type}

/-- **The verdict depends on what was noticed first.** The model is the full log of the lamp.
Start with the first description, add `onlyA` and `both`, and let exactly these two be bound to
their equations. Then the only cause of the light is the switch `a`. Start with the second
description, add `onlyB` and `both`, and let exactly these two be bound. Then the only cause is
the switch `b`. -/
theorem normal_depends_on_order (u : U) :
    (∀ C, NormalCause (lampThree (U := U)) u
      (AllObey lampThree u fun k => k = .onlyA ∨ k = .both) C .lit ↔ C = fun k => k = .a) ∧
    ∀ C, NormalCause (lampThree (U := U)) u
      (AllObey lampThree u fun k => k = .onlyB ∨ k = .both) C .lit ↔ C = fun k => k = .b := by
  have three := both_descriptions_right (U := U)
  have key : ∀ {e : Via → LampThree} {B : LampThree → Prop}, (∀ i j, e i = e j → i = j) →
      Refines e (lampThree (U := U)) lampVia → (∀ k, B k ↔ ∀ i, e i ≠ k) → ∀ C,
      NormalCause (lampThree (U := U)) u (AllObey lampThree u B) C (e .lit) ↔
        C = fun k => k = e .direct := by
    intro e B inj ref hB C
    rw [show B = fun k => ∀ i, e i ≠ k from funext fun k => propext (hB k), allObey_new,
      normalCause_iff (W := fun _ => Bool) inj ref]
    constructor
    · rintro ⟨C, c, rfl⟩
      rw [(via_only_cause_in_all .modified u C).mp (normalCause_all.mp c)]
      exact image_single e _
    · rintro rfl
      exact ⟨_, normalCause_all.mpr ((via_only_cause_in_all .modified u _).mpr rfl),
        (image_single e _).symm⟩
  constructor
  · refine key (e := fun i => (Via.first i).inThree)
      (by intro i j; cases i <;> cases j <;> decide)
      (Refines.trans (by intro i j; cases i <;> cases j <;> decide) three.1
        first_names.refines) fun k => ⟨?_, fun h => ?_⟩
    · rintro (rfl | rfl) i <;> cases i <;> decide
    · cases k with
      | a => exact absurd rfl (h .direct)
      | b => exact absurd rfl (h .backup)
      | onlyB => exact absurd rfl (h .via)
      | onlyA => exact .inl rfl
      | both => exact .inr rfl
      | lit => exact absurd rfl (h .lit)
  · refine key (e := fun i => (Via.second i).inThree)
      (by intro i j; cases i <;> cases j <;> decide)
      (Refines.trans (by intro i j; cases i <;> cases j <;> decide) three.2
        second_names.refines) fun k => ⟨?_, fun h => ?_⟩
    · rintro (rfl | rfl) i <;> cases i <;> decide
    · cases k with
      | a => exact absurd rfl (h .backup)
      | b => exact absurd rfl (h .direct)
      | onlyB => exact .inl rfl
      | onlyA => exact absurd rfl (h .via)
      | both => exact .inr rfl
      | lit => exact absurd rfl (h .lit)

end

end WhichStep.Structural
