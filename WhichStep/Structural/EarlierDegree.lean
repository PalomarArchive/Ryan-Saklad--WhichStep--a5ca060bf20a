module

public import WhichStep.Structural.Contributors

/-! # The earlier degree of responsibility

Chockler and Halpern (2004) give a number to a cause `x` of `y`. It is `1/(k+1)`, where `k` is
the least number of other variables that must be changed before `y` depends on `x`. The number
is `0` if `x` is no cause of `y`. This file states their definition for each of the three
versions of the Halpern-Pearl definition (`earlierDegree`).

The degree is `1` if and only if `x` passes alone in the modified version
(`earlierDegree_eq_one_iff`). One added variable makes it `1`. If `x` does not pass alone, then
another added variable makes it `0` (`earlier_degree_moves`). In the lamp with two switches, each
switch has the degree `1/2` under the two older versions (`lamp_earlierDegree`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## The definition -/

section

variable {U κ : Type} {W : κ → Type}

/-- The version `v` **accepts** the contingency `w` for the group `C` and the outcome `y`. The
original version accepts every contingency. The updated version accepts `w` if condition (ii)
also holds when only a part of it is set. The modified version accepts `w` if it sets variables
only to their actual values. -/
def Version.Accepts (v : Version) (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ)
    (w : Act W) : Prop :=
  Contingency N u C y w ∧ match v with
    | .original => True
    | .updated => ∀ P Z : κ → Prop, N.solve u (reset N u C w P Z) y = N.actual u y
    | .modified => ∀ k, w k = none ∨ w k = some (N.actual u k)

variable {N : Model U κ W} {u : U} {x y : κ} {C : κ → Prop} {v : Version} {n : Nat}

/-- **A group that passes in the modified version** has a contingency which sets variables only
to their actual values. All three versions accept it. -/
theorem held_contingency (p : Passes N u (Keeps N u y) C) : ∃ w : Act W,
    (∀ k, w k = none ∨ w k = some (N.actual u k)) ∧ ∀ v : Version, v.Accepts N u C y w := by
  obtain ⟨d, b, ne⟩ := p
  have ne : N.solve u d y ≠ N.actual u y := ne
  let w : Act W := fun k => if C k ∨ k = y then none else d k
  have held : ∀ k, w k = none ∨ w k = some (N.actual u k) := by
    intro k
    by_cases c : C k ∨ k = y
    · exact .inl (ite_eq_left c)
    · rw [show w k = d k from ite_eq_right c]
      exact (b k).resolve_left (fun t => c (.inl t))
  have safe : ∀ P Z : κ → Prop, N.solve u (reset N u C w P Z) y = N.actual u y := by
    intro P Z
    refine congrFun (budget_empty N u fun k => .inr ?_) y
    by_cases c : C k
    · exact .inr (reset_group c)
    · cases hw : w k with
      | some a =>
        have ha : a = N.actual u k := by
          rcases held k with q | q
          · exact absurd (hw.symm.trans q) nofun
          · exact Option.some.inj (hw.symm.trans q)
        by_cases hP : P k
        · exact .inr ((reset_set c hw hP).trans (congrArg some ha))
        · exact .inl (reset_unset c hw hP)
      | none =>
        by_cases hZ : Z k
        · exact .inr (reset_back c hw hZ)
        · exact .inl (reset_free c hw hZ)
  have same : N.solve u (setGroup C (N.solve u d) w) y = N.solve u d y := by
    apply N.hold u d _ (fun _ => True) (fun _ _ _ _ => trivial) _ y trivial
    intro k _
    by_cases c : C k
    · exact .inr (ite_eq_left c)
    · left
      refine (show setGroup C (N.solve u d) w k = w k from ite_eq_right c).trans ?_
      by_cases q : k = y
      · refine (show w k = none from ite_eq_left (.inr q)).trans ?_
        rcases (b k).resolve_left c with e | e
        · exact e.symm
        · subst q
          exact absurd (N.solve_set e) ne
      · exact ite_eq_right (fun t => t.elim c q)
  refine ⟨w, held, fun v => ⟨⟨fun k c => ite_eq_left c, ⟨N.solve u d, by rw [same]; exact ne⟩,
    safe _⟩, ?_⟩⟩
  cases v with
  | original => trivial
  | updated => exact safe
  | modified => exact held

/-- In each version, a group passes if and only if the version accepts some contingency for
it. -/
theorem Version.passes_iff (v : Version) : v.Passes N u C y ↔ ∃ w, v.Accepts N u C y w := by
  cases v with
  | original => exact ⟨fun ⟨w, h⟩ => ⟨w, h, trivial⟩, fun ⟨w, h, _⟩ => ⟨w, h⟩⟩
  | updated => exact Iff.rfl
  | modified =>
    constructor
    · intro p
      obtain ⟨w, _, h⟩ := held_contingency p
      exact ⟨w, h .modified⟩
    · rintro ⟨w, h, held⟩
      obtain ⟨c, ne⟩ := h.changes
      refine ⟨_, fun k => ?_, ne⟩
      by_cases q : C k
      · exact .inl q
      · right
        rw [show setGroup C c w k = w k from ite_eq_right q]
        exact held k

/-- `y` **depends** on `x` after at most `n` other variables are changed. The version accepts a
contingency `w` for `x`, and `w` gives a value other than the actual one to at most `n`
variables. The list `l` contains them. Holding a variable at its actual value is no change. -/
def DependsAfter (v : Version) (N : Model U κ W) (u : U) (x y : κ) (n : Nat) : Prop :=
  ∃ w, v.Accepts N u (fun k => k = x) y w ∧ ∃ l : List κ, l.length ≤ n ∧
    ∀ k, k ∈ l ∨ w k = none ∨ w k = some (N.actual u k)

/-- The **earlier degree** of Chockler and Halpern (2004). If `x` on its own is a cause of `y`,
it is `1/(k+1)`, where `k` is the least number of other variables that must be changed before
`y` depends on `x`. It is `0` if `x` is no cause of `y`. The definition can be read for each of
the three versions. -/
noncomputable def earlierDegree (v : Version) (N : Model U κ W) (u : U) (x y : κ) : Rat :=
  if v.Cause N u (fun k => k = x) y ∧ ∃ n, DependsAfter v N u x y n then
    1 / ((leastNumber (DependsAfter v N u x y) : Rat) + 1) else 0

/-- **No change is needed** if and only if `x` passes alone in the modified version. -/
theorem dependsAfter_zero :
    DependsAfter v N u x y 0 ↔ Passes N u (Keeps N u y) (fun k => k = x) := by
  constructor
  · rintro ⟨w, acc, l, len, held⟩
    refine (Version.passes_iff .modified).mpr ⟨w, acc.1, fun k => (held k).resolve_left ?_⟩
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp len)]
    exact List.not_mem_nil
  · intro p
    obtain ⟨w, held, acc⟩ := held_contingency p
    exact ⟨w, acc v, [], Nat.le_refl 0, fun k => .inr (held k)⟩

/-- **When the earlier degree is `1`.** This holds if and only if `x` passes alone in the
modified version. -/
theorem earlierDegree_eq_one_iff (xy : x ≠ y) :
    earlierDegree v N u x y = 1 ↔ Passes N u (Keeps N u y) (fun k => k = x) := by
  constructor
  · intro h
    by_cases c : v.Cause N u (fun k => k = x) y ∧ ∃ n, DependsAfter v N u x y n
    · obtain ⟨n, hn, below⟩ := exists_least c.2
      rw [show earlierDegree v N u x y = _ from ite_eq_left c, leastNumber_eq hn below] at h
      have zero : n = 0 := by
        have pos : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
        have : (n : Rat) = 0 := by grind
        exact Rat.natCast_eq_zero_iff.mp this
      exact dependsAfter_zero.mp (zero ▸ hn)
    · rw [show earlierDegree v N u x y = 0 from ite_eq_right c] at h
      exact absurd h (by grind)
  · intro p
    have zero := (dependsAfter_zero (v := v)).mpr p
    rw [show earlierDegree v N u x y = _ from
      ite_eq_left ⟨(Version.single xy).mpr (v.of_modified p), 0, zero⟩,
      leastNumber_eq zero (fun m l => absurd l (Nat.not_lt_zero m))]
    grind

end

section

variable {U ι : Type} {V : ι → Type}

/-- **One added variable makes the earlier degree `1`, and another one makes it `0`.** Let `x`
be before `y`, and let both have at least two values. The first refinement gives `x` the
degree `1`. The second one gives `x` the degree `0` in every context in which `x` does not pass
alone in the modified version. All this holds for each of the three versions. -/
theorem earlier_degree_moves (M : Model U ι V) {x y : ι} (before : M.rank x < M.rank y)
    (hx : ∀ a : V x, ∃ b, b ≠ a) (hy : ∀ a : V y, ∃ b, b ≠ a) :
    (∃ N : Model U (ι ⊕ Unit) (Sum.elim V (fun _ => Bool)), Refines (Sum.inl (α := ι)) N M ∧
      ∀ (v : Version) (u : U), earlierDegree v N u (.inl x) (.inl y) = 1) ∧
    ∃ N : Model U (ι ⊕ Unit) (Sum.elim V (fun _ => V y)), Refines (Sum.inl (α := ι)) N M ∧
      ∀ (v : Version) (u : U), ¬ Passes M u (Keeps M u y) (fun k => k = x) →
        earlierDegree v N u (.inl x) (.inl y) = 0 := by
  have xy : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ before)
  obtain ⟨N, ref, cause⟩ := one_variable_blames M before hx hy
  obtain ⟨N', ref', clear⟩ := one_variable_clears M xy
  exact ⟨⟨N, ref, fun v u => (earlierDegree_eq_one_iff (fun q => xy (Sum.inl.inj q))).mpr
      (cause .modified u).2.1⟩,
    N', ref', fun v u no => ite_eq_right fun c => no ((clear v u).mp c.1)⟩

/-- **The lamp with two switches.** Under the original and the updated version, the switch `a` has
the earlier degree `1/2` for the light, because the other switch has to be turned off first.
Under the modified version it has the degree `0`, because it is no cause on its own. -/
theorem lamp_earlierDegree (u : U) :
    earlierDegree .original (lamp (U := U)) u .a .lit = 1 / 2 ∧
    earlierDegree .updated (lamp (U := U)) u .a .lit = 1 / 2 ∧
    earlierDegree .modified (lamp (U := U)) u .a .lit = 0 := by
  obtain ⟨yes, no⟩ := lamp_verdicts u
  have single := fun v : Version => Version.single (v := v) (N := lamp (U := U)) (u := u)
    (show Lamp.a ≠ .lit by decide)
  have half : ∀ v : Version, v.Passes (lamp (U := U)) u (fun k => k = .a) .lit →
      earlierDegree v (lamp (U := U)) u .a .lit = 1 / 2 := by
    intro v p
    -- a contingency can only set the other switch
    have one : DependsAfter v (lamp (U := U)) u .a .lit 1 := by
      obtain ⟨w, acc⟩ := v.passes_iff.mp p
      refine ⟨w, acc, [.b], Nat.le_refl 1, fun k => ?_⟩
      cases k with
      | a => exact .inr (.inl (acc.1.others _ (.inl rfl)))
      | b => exact .inl (List.mem_singleton.mpr rfl)
      | lit => exact .inr (.inl (acc.1.others _ (.inr rfl)))
    have zero : ¬ DependsAfter v (lamp (U := U)) u .a .lit 0 := fun h =>
      no ((single .modified).mpr (dependsAfter_zero.mp h))
    rw [show earlierDegree v (lamp (U := U)) u .a .lit = _ from
      ite_eq_left ⟨(single v).mpr p, 1, one⟩, leastNumber_eq one fun m l h => zero
        (Nat.lt_one_iff.mp l ▸ h)]
    grind
  exact ⟨half .original (original_of_updated yes.2.1), half .updated yes.2.1,
    ite_eq_right fun c => no c.1⟩

end

end WhichStep.Structural
