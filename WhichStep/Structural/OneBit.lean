module

public import WhichStep.Structural.OneBitStatement

/-! # One added bit per variable is enough

Directly before each old variable `j` with something before it, add one bit. It turns on when
some old variable before `j` has changed. There is an override at `j` if something before `j` has
changed and the bit of `j` is off (`Over`). Then `j` stops following its equation.

The new equation of `j` returns the value `follow`. Let `e` be the actual value of `j` if there
is an override at an earlier variable, and otherwise the value that the old equation gives
(`expected`). Without an override at `j`, the value is `e`. With an override, let `T` be the
group of the variables before `j` whose values differ from their actual values and from the
values that their new equations give. These have been set. If `e` is the actual value of `j` and
`T` is in the chosen family, then `j` takes a fixed other value. Otherwise it takes its actual
value.

If no bit is set, then there is no override, and the old equations run (`bits_refines`). A group
that passes is in the family (`bits_sound`), and each group in the family passes
(`bits_complete`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι : Type} {V : ι → Type}

/-! ## The new equations -/

/-- There is an **override** at `j`: something before `j` has changed, and the bit of `j` is
off. -/
def Over (M : Model U ι V) (u : U) (x : (i : ι) → V i) (h : ι → Bool) (j : ι) : Prop :=
  changed M u x j ∧ h j = false

/-- The value of `j` without an override at `j`. It is the actual value if there is an override
earlier. Otherwise it is the value that the old equation gives. -/
noncomputable def expected (M : Model U ι V) (u : U) (x : (i : ι) → V i) (h : ι → Bool)
    (j : ι) : V j :=
  if ∃ i, M.rank i < M.rank j ∧ Over M u x h i then M.actual u j else M.eqn u j (fun i _ => x i)

/-- The value that the new equation gives to `j`. The family of `j` is `F u j`, and `b u j` is
the fixed value that `j` takes when it changes because of the family. -/
noncomputable def follow (M : Model U ι V) (F : U → ι → (ι → Prop) → Prop)
    (b : U → (i : ι) → V i) (u : U) (x : (i : ι) → V i) (h : ι → Bool) (j : ι) : V j :=
  if Over M u x h j then
    if expected M u x h j = M.actual u j ∧ F u j (fun i => ∃ _ : M.rank i < M.rank j,
        x i ≠ M.actual u i ∧ x i ≠ follow M F b u x h i)
      then b u j else M.actual u j
  else expected M u x h j
termination_by M.rank j

variable (M : Model U ι V) (F : U → ι → (ι → Prop) → Prop) (b : U → (i : ι) → V i) (u : U)

/-- Whether there is an override at `j` depends only on the variables before `j` and on the bit
of `j`. -/
theorem over_local {x x' : (i : ι) → V i} {h h' : ι → Bool} {j : ι}
    (hx : ∀ i, M.rank i < M.rank j → x i = x' i) (hh : h j = h' j) :
    Over M u x h j ↔ Over M u x' h' j := by
  unfold Over
  rw [changed_local M u hx, hh]

/-- The new equation of `j` depends only on the variables before `j`, and on the bits up to the
one of `j`. -/
theorem follow_local {x x' : (i : ι) → V i} {h h' : ι → Bool} (j : ι)
    (hx : ∀ i, M.rank i < M.rank j → x i = x' i)
    (hh : ∀ i, M.rank i ≤ M.rank j → (Over M u x h i ↔ Over M u x' h' i)) :
    follow M F b u x h j = follow M F b u x' h' j := by
  have key : ∀ r j, M.rank j = r → (∀ i, M.rank i < M.rank j → x i = x' i) →
      (∀ i, M.rank i ≤ M.rank j → (Over M u x h i ↔ Over M u x' h' i)) →
      follow M F b u x h j = follow M F b u x' h' j := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro j hr hx hh
      have below : ∀ i, M.rank i < M.rank j → follow M F b u x h i = follow M F b u x' h' i :=
        fun i l => ih _ (hr ▸ l) i rfl (fun k lk => hx k (Nat.lt_trans lk l))
          (fun k lk => hh k (Nat.le_trans lk (Nat.le_of_lt l)))
      have set : (fun i => ∃ _ : M.rank i < M.rank j,
            x i ≠ M.actual u i ∧ x i ≠ follow M F b u x h i) =
          (fun i => ∃ _ : M.rank i < M.rank j,
            x' i ≠ M.actual u i ∧ x' i ≠ follow M F b u x' h' i) := by
        funext i
        refine propext ⟨fun ⟨l, p, q⟩ => ⟨l, ?_⟩, fun ⟨l, p, q⟩ => ⟨l, ?_⟩⟩
        · rw [← hx i l, ← below i l]
          exact ⟨p, q⟩
        · rw [hx i l, below i l]
          exact ⟨p, q⟩
      have earlier : (∃ i, M.rank i < M.rank j ∧ Over M u x h i) ↔
          ∃ i, M.rank i < M.rank j ∧ Over M u x' h' i :=
        ⟨fun ⟨i, l, o⟩ => ⟨i, l, (hh i (Nat.le_of_lt l)).mp o⟩,
          fun ⟨i, l, o⟩ => ⟨i, l, (hh i (Nat.le_of_lt l)).mpr o⟩⟩
      have eqn : M.eqn u j (fun i _ => x i) = M.eqn u j (fun i _ => x' i) := by
        congr 1
        funext i l
        exact hx i l
      have e : expected M u x h j = expected M u x' h' j := by
        unfold expected
        rw [eqn]
        simp only [earlier]
      rw [follow, follow, set, e]
      simp only [hh j (Nat.le_refl _)]
  exact key _ j rfl hx hh

/-- Without an override earlier than `j`, the expected value is the one that the old equation
gives. -/
theorem expected_plain {x : (i : ι) → V i} {h : ι → Bool} {j : ι}
    (none_over : ∀ i, M.rank i < M.rank j → ¬ Over M u x h i) :
    expected M u x h j = M.eqn u j (fun i _ => x i) :=
  ite_eq_right (fun ⟨i, l, o⟩ => none_over i l o)

/-- Without an override at `j` or earlier, the new equation is the old one. -/
theorem follow_plain {x : (i : ι) → V i} {h : ι → Bool} {j : ι} (here : ¬ Over M u x h j)
    (none_over : ∀ i, M.rank i < M.rank j → ¬ Over M u x h i) :
    follow M F b u x h j = M.eqn u j (fun i _ => x i) := by
  rw [follow, ite_eq_right here]
  exact expected_plain M u none_over

/-! ## The refinement -/

/-- The model with the added bits. -/
noncomputable def withBits : Model U (ι ⊕ Later M) (Sum.elim V (fun _ => Bool)) where
  rank | .inl i => 2 * M.rank i + 1 | .inr c => 2 * M.rank c.1
  eqn u k p := match k, p with
    | .inl j, p => follow M F b u
        (fun i => if l : 2 * M.rank i + 1 < 2 * M.rank j + 1 then p (.inl i) l else M.actual u i)
        (fun i => if l : (∃ k, M.rank k < M.rank i) ∧ 2 * M.rank i < 2 * M.rank j + 1
          then p (.inr ⟨i, l.1⟩) l.2 else true) j
    | .inr c, p => decide (changed M u
        (fun i => if l : 2 * M.rank i + 1 < 2 * M.rank c.1 then p (.inl i) l else M.actual u i)
        c.1)

variable {D : Act (Sum.elim V (fun _ : Later M => Bool))}

/-- The values of the old variables. -/
noncomputable abbrev bitsOld (D : Act (Sum.elim V (fun _ : Later M => Bool))) : (i : ι) → V i :=
  fun i => (withBits M F b).solve u D (.inl i)

/-- The values of the bits. A variable with nothing before it has no bit. It counts as on. -/
noncomputable def bitsNew (D : Act (Sum.elim V (fun _ : Later M => Bool))) : ι → Bool := fun i =>
  if l : ∃ k, M.rank k < M.rank i then (withBits M F b).solve u D (.inr ⟨i, l⟩) else true

/-- The bit of a variable that has one. -/
theorem bitsNew_eq {i : ι} (l : ∃ k, M.rank k < M.rank i) :
    bitsNew M F b u D i = (withBits M F b).solve u D (.inr ⟨i, l⟩) :=
  dite_eq_left l

/-- An old variable follows the new equation, if it is not set. -/
theorem bits_old {j : ι} (h : D (.inl j) = none) :
    bitsOld M F b u D j = follow M F b u (bitsOld M F b u D) (bitsNew M F b u D) j := by
  refine (Model.solve_free _ h).trans ?_
  have seen : ∀ i, M.rank i < M.rank j →
      (if l : 2 * M.rank i + 1 < 2 * M.rank j + 1 then
        (withBits M F b).solve u D (.inl i) else M.actual u i) = bitsOld M F b u D i :=
    fun i l => dite_eq_left (show 2 * M.rank i + 1 < 2 * M.rank j + 1 by omega)
  refine follow_local M F b u j seen (fun i l => over_local M u
    (fun k lk => seen k (Nat.lt_of_lt_of_le lk l)) ?_)
  by_cases q : ∃ k, M.rank k < M.rank i
  · rw [bitsNew_eq M F b u q]
    exact dite_eq_left ⟨q, show 2 * M.rank i < 2 * M.rank j + 1 by omega⟩
  · have off : bitsNew M F b u D i = true := dite_eq_right q
    exact (dite_eq_right (fun h => q h.1)).trans off.symm

/-- A bit that is not set tells whether something before its variable has changed. -/
theorem bits_new {i : ι} (h : ∀ l : ∃ k, M.rank k < M.rank i, D (.inr ⟨i, l⟩) = none) :
    ¬ Over M u (bitsOld M F b u D) (bitsNew M F b u D) i := by
  rintro ⟨c, off⟩
  have l : ∃ k, M.rank k < M.rank i := c.imp fun _ h => h.1
  rw [bitsNew_eq M F b u l, Model.solve_free _ (h l)] at off
  refine of_decide_eq_false off ((changed_local M u (fun k lk => ?_)).mp c)
  have lk : M.rank k < M.rank i := lk
  have seen : (if l : 2 * M.rank k + 1 < 2 * M.rank i then
      (withBits M F b).solve u D (.inl k) else M.actual u k) = bitsOld M F b u D k :=
    dite_eq_left (show 2 * M.rank k + 1 < 2 * M.rank i by omega)
  exact seen.symm

/-- **It is a refinement.** If only old variables are set, then there is no override. -/
theorem bits_refines : Refines (Sum.inl (α := ι)) (withBits M F b) M := by
  intro u d D hD i
  have quiet : ∀ j, ¬ Over M u (bitsOld M F b u D) (bitsNew M F b u D) j :=
    fun j => bits_new M F b u (fun l => hD.2 _ (fun _ q => by cases q))
  have : bitsOld M F b u D = M.solve u d := by
    apply Model.solve_unique
    intro j
    cases hd : d j with
    | some v => exact Model.solve_set _ ((hD.1 j).trans hd)
    | none =>
      rw [bits_old M F b u ((hD.1 j).trans hd)]
      exact follow_plain M F b u (quiet j) (fun k _ => quiet k)
  exact congrFun this i

/-- All bits are off in the actual state. -/
theorem bits_actual (c : Later M) : (withBits M F b).actual u (.inr c) = false := by
  refine (Model.solve_free _ rfl).trans (decide_eq_false ?_)
  rintro ⟨i, l, n⟩
  refine n ((dite_eq_left (show 2 * M.rank i + 1 < 2 * M.rank c.1 by omega)).trans ?_)
  exact (bits_refines M F b).actual u i

/-! ## The passing groups -/

variable {M F b}

/-- **Every passing group is in the family.** Changed bits do not help. -/
theorem bits_sound (ch : Choice M F) {y : ι} {G : ι ⊕ Later M → Prop} (hy : ¬ G (.inl y))
    (p : Passes (withBits M F b) u (Keeps (withBits M F b) u (.inl y)) G) :
    F u y (fun i => G (.inl i)) := by
  obtain ⟨D, budget, moved⟩ := p
  have act : ∀ i, (withBits M F b).actual u (.inl i) = M.actual u i :=
    (bits_refines M F b).actual u
  have moved : bitsOld M F b u D y ≠ M.actual u y := fun q => moved (q.trans (act y).symm)
  have free : D (.inl y) = none := by
    rcases budget (.inl y) with h | h | h
    · exact absurd h hy
    · exact h
    · exact absurd ((Model.solve_set _ h).trans (act y)) moved
  -- a variable that differs from its actual value and from its equation has been set
  have paid : ∀ i, bitsOld M F b u D i ≠ M.actual u i →
      bitsOld M F b u D i ≠ follow M F b u (bitsOld M F b u D) (bitsNew M F b u D) i →
      G (.inl i) := by
    intro i n n'
    rcases budget (.inl i) with h | h | h
    · exact h
    · exact absurd (bits_old M F b u h) n'
    · exact absurd ((Model.solve_set _ h).trans (act i)) n
  have value := bits_old M F b u free
  by_cases here : Over M u (bitsOld M F b u D) (bitsNew M F b u D) y
  · -- an override at `y`: the new equation has checked the group
    rw [follow, ite_eq_left here] at value
    split at value
    · next h => exact ch.up u y _ _ (fun i ⟨_, n, n'⟩ => paid i n n') h.2
    · exact absurd value moved
  · by_cases earlier : ∃ i, M.rank i < M.rank y ∧
        Over M u (bitsOld M F b u D) (bitsNew M F b u D) i
    · -- an override earlier: `y` keeps its actual value
      rw [follow, ite_eq_right here] at value
      exact absurd (value.trans (ite_eq_left earlier)) moved
    · -- no override: the old model does the same
      have none_over : ∀ i, M.rank i < M.rank y →
          ¬ Over M u (bitsOld M F b u D) (bitsNew M F b u D) i := fun i l o => earlier ⟨i, l, o⟩
      have same : ∀ i, i = y ∨ M.rank i < M.rank y →
          bitsOld M F b u D i = M.solve u (fun i => D (.inl i)) i := by
        have key : ∀ r i, M.rank i = r → i = y ∨ M.rank i < M.rank y →
            bitsOld M F b u D i = M.solve u (fun i => D (.inl i)) i := by
          intro r
          induction r using Nat.strongRecOn with
          | ind r ih =>
            intro i hr l
            have down : ∀ k, M.rank k < M.rank i → M.rank k < M.rank y := fun k lk =>
              l.elim (fun q => q ▸ lk) (Nat.lt_trans lk)
            cases h : D (.inl i) with
            | some v =>
              exact (Model.solve_set _ h).trans (M.solve_set (d := fun i => D (.inl i)) h).symm
            | none =>
              have quiet : ¬ Over M u (bitsOld M F b u D) (bitsNew M F b u D) i :=
                l.elim (fun q => q ▸ here) (none_over i)
              refine (bits_old M F b u h).trans ((follow_plain M F b u quiet
                (fun k lk => none_over k (down k lk))).trans
                  (Eq.trans ?_ (M.solve_free (d := fun i => D (.inl i)) h).symm))
              congr 1
              funext k lk
              exact ih _ (hr ▸ lk) k rfl (.inr (down k lk))
        exact fun i => key _ i rfl
      refine ch.keep u y _ hy ⟨fun i => D (.inl i), fun i => ?_, fun q => moved ?_⟩
      · exact (budget (.inl i)).imp id (fun h => h.imp id (fun h => h.trans (congrArg _ (act i))))
      · exact (same y (.inl rfl)).trans q

/-! ### Every group in the family passes -/

section

variable (M F b)

/-- The state that is aimed at. The members of `C` have their fixed other values, and all other
variables are actual. -/
noncomputable def aim (C : ι → Prop) : (i : ι) → V i :=
  fun i => if C i then b u i else M.actual u i

/-- The member of `C` at which the first override is needed. Its old equation gives a value
other than the actual one, and the old equations of the earlier members do not. -/
def First (C : ι → Prop) (i : ι) : Prop :=
  C i ∧ M.eqn u i (fun k _ => aim M b u C k) ≠ M.actual u i ∧
    ∀ k, C k → M.rank k < M.rank i → M.eqn u k (fun j _ => aim M b u C j) = M.actual u k

/-- The bit of `i` is held off in two cases. The first override is needed at `i`. Or `i` is the
outcome, and it is expected to have its actual value. -/
def Held (C : ι → Prop) (y i : ι) : Prop :=
  First M b u C i ∨
    i = y ∧ ((∃ k, First M b u C k) ∨ M.eqn u y (fun k _ => aim M b u C k) = M.actual u y)

/-- **The intervention for a group `C`.** Its members get their fixed other values. The other old
variables before `y` are held. Bits are held off where this is needed. -/
noncomputable def plan (C : ι → Prop) (y : ι) : Act (Sum.elim V (fun _ : Later M => Bool))
  | .inl i =>
    if C i then some (b u i) else if M.rank i < M.rank y then some (M.actual u i) else none
  | .inr c => if Held M b u C y c.1 then some false else none

end

section

variable {C : ι → Prop} {y : ι} (inside : ∀ i, C i → M.rank i < M.rank y)

/-- If the old equation of a member of `C` does not give the actual value, then the first
override is needed at this member or earlier. -/
theorem first_exists {i : ι} (hi : C i)
    (ne : M.eqn u i (fun k _ => aim M b u C k) ≠ M.actual u i) :
    First M b u C i ∨ ∃ k, First M b u C k ∧ M.rank k < M.rank i := by
  have key : ∀ r i, M.rank i = r → C i →
      M.eqn u i (fun k _ => aim M b u C k) ≠ M.actual u i →
      First M b u C i ∨ ∃ k, First M b u C k ∧ M.rank k < M.rank i := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hr hi ne
      by_cases h : ∃ k, C k ∧ M.rank k < M.rank i ∧
          M.eqn u k (fun j _ => aim M b u C j) ≠ M.actual u k
      · obtain ⟨k, hk, l, n⟩ := h
        rcases ih _ (hr ▸ l) k rfl hk n with f | ⟨j, f, lj⟩
        · exact .inr ⟨k, f, l⟩
        · exact .inr ⟨j, f, Nat.lt_trans lj l⟩
      · exact .inl ⟨hi, ne, fun k hk l => Classical.byContradiction fun n => h ⟨k, hk, l, n⟩⟩
  exact key _ i rfl hi ne

/-- The old variables before `y` are where they should be. -/
theorem plan_old {i : ι} (l : M.rank i < M.rank y) :
    bitsOld M F b u (plan M b u C y) i = aim M b u C i := by
  unfold aim
  by_cases h : C i
  · rw [ite_eq_left h]
    exact Model.solve_set _ (ite_eq_left h)
  · rw [ite_eq_right h]
    exact Model.solve_set _ ((ite_eq_right h).trans (ite_eq_left l))

/-- Before `y` there is an override exactly where it is needed. -/
theorem plan_over {i : ι} (l : M.rank i < M.rank y) :
    Over M u (bitsOld M F b u (plan M b u C y)) (bitsNew M F b u (plan M b u C y)) i ↔
      First M b u C i := by
  constructor
  · intro o
    refine Classical.byContradiction fun n => bits_new M F b u (fun _ => ite_eq_right ?_) o
    rintro (h | ⟨q, _⟩)
    · exact n h
    · exact Nat.lt_irrefl _ (q ▸ l)
  · intro f
    -- something before `i` has changed, since the equation of `i` gives another value
    have ch : ∃ k, M.rank k < M.rank i ∧ aim M b u C k ≠ M.actual u k := by
      refine Classical.byContradiction fun n => f.2.1 ?_
      rw [actual_eqn]
      congr 1
      funext k lk
      exact Classical.byContradiction fun ne => n ⟨k, lk, ne⟩
    obtain ⟨k, lk, ne⟩ := ch
    refine ⟨⟨k, lk, ?_⟩, ?_⟩
    · rw [plan_old u (Nat.lt_trans lk l)]
      exact ne
    · rw [bitsNew_eq M F b u ⟨k, lk⟩]
      exact Model.solve_set _ (ite_eq_left (.inl f))

/-- The expected value of a variable before `y`, or of `y` itself. -/
theorem plan_expected {i : ι} (l : M.rank i ≤ M.rank y) :
    expected M u (bitsOld M F b u (plan M b u C y)) (bitsNew M F b u (plan M b u C y)) i =
      if ∃ k, M.rank k < M.rank i ∧ First M b u C k then M.actual u i
        else M.eqn u i (fun k _ => aim M b u C k) := by
  have over : (∃ k, M.rank k < M.rank i ∧ Over M u (bitsOld M F b u (plan M b u C y))
      (bitsNew M F b u (plan M b u C y)) k) ↔ ∃ k, M.rank k < M.rank i ∧ First M b u C k :=
    ⟨fun ⟨k, lk, o⟩ => ⟨k, lk, (plan_over u (Nat.lt_of_lt_of_le lk l)).mp o⟩,
      fun ⟨k, lk, f⟩ => ⟨k, lk, (plan_over u (Nat.lt_of_lt_of_le lk l)).mpr f⟩⟩
  have eqn : M.eqn u i (fun k _ => bitsOld M F b u (plan M b u C y) k) =
      M.eqn u i (fun k _ => aim M b u C k) := by
    congr 1
    funext k lk
    exact plan_old u (Nat.lt_of_lt_of_le lk l)
  unfold expected
  rw [eqn]
  simp only [over]

include inside

/-- **The new equation of each member of `C` gives its actual value.** So the members count as
set. -/
theorem plan_follow {i : ι} (hi : C i) :
    follow M F b u (bitsOld M F b u (plan M b u C y)) (bitsNew M F b u (plan M b u C y)) i =
      M.actual u i := by
  have l := inside i hi
  have e := plan_expected (F := F) (b := b) (C := C) u (Nat.le_of_lt l)
  by_cases f : First M b u C i
  · rw [follow, ite_eq_left ((plan_over u l).mpr f)]
    refine ite_eq_right (fun h => f.2.1 ?_)
    rw [← h.1, e]
    exact (ite_eq_right (fun ⟨k, lk, g⟩ => g.2.1 (f.2.2 k g.1 lk))).symm
  · rw [follow, ite_eq_right (fun o => f ((plan_over u l).mp o)), e]
    split
    · rfl
    · next h =>
      refine Classical.byContradiction fun ne => ?_
      rcases first_exists u hi ne with g | ⟨k, g, lk⟩
      · exact f g
      · exact h ⟨k, lk, g⟩

/-- **Every group in the family passes.** -/
theorem bits_complete (ch : Choice M F) (hb : ∀ i, b u i ≠ M.actual u i) (chosen : F u y C) :
    Passes (withBits M F b) u (Keeps (withBits M F b) u (.inl y)) (old C) := by
  have yC : ¬ C y := fun h => Nat.lt_irrefl _ (inside y h)
  have act : ∀ i, (withBits M F b).actual u (.inl i) = M.actual u i :=
    (bits_refines M F b).actual u
  refine ⟨plan M b u C y, ?_, ?_⟩
  · rintro (i | c)
    · by_cases h : C i
      · exact .inl ⟨i, h, rfl⟩
      · by_cases l : M.rank i < M.rank y
        · exact .inr (.inr (((ite_eq_right h).trans (ite_eq_left l)).trans
            (congrArg some (act i).symm)))
        · exact .inr (.inl ((ite_eq_right h).trans (ite_eq_right l)))
    · by_cases h : Held M b u C y c.1
      · exact .inr (.inr ((ite_eq_left h).trans (congrArg some (bits_actual M F b u c).symm)))
      · exact .inr (.inl (ite_eq_right h))
  · -- some variable before `y` has changed
    obtain ⟨i, hi⟩ : ∃ i, C i := Classical.byContradiction fun n =>
      ch.empty u y (ch.up u y _ _ (fun i hi => n ⟨i, hi⟩) chosen)
    have off : ∀ i, C i → bitsOld M F b u (plan M b u C y) i = b u i := fun i hi =>
      (plan_old u (inside i hi)).trans (ite_eq_left hi)
    have changed : changed M u (bitsOld M F b u (plan M b u C y)) y :=
      ⟨i, inside i hi, by rw [off i hi]; exact hb i⟩
    -- the new equation of `y` finds out that `C` has been set
    have group : (fun i => ∃ _ : M.rank i < M.rank y,
        bitsOld M F b u (plan M b u C y) i ≠ M.actual u i ∧
        bitsOld M F b u (plan M b u C y) i ≠ follow M F b u (bitsOld M F b u (plan M b u C y))
          (bitsNew M F b u (plan M b u C y)) i) = C := by
      funext i
      refine propext ⟨fun ⟨l, n, _⟩ => Classical.byContradiction fun h => n ?_, fun h =>
        ⟨inside i h, ?_⟩⟩
      · exact (plan_old u l).trans (ite_eq_right h)
      · rw [plan_follow u inside h, off i h]
        exact ⟨hb i, hb i⟩
    have free : plan M b u C y (.inl y) = none :=
      (ite_eq_right yC).trans (ite_eq_right (Nat.lt_irrefl _))
    have value := bits_old M F b u free
    have e := plan_expected (F := F) (b := b) (C := C) u (Nat.le_refl (M.rank y))
    have iffs : (∃ k, M.rank k < M.rank y ∧ First M b u C k) ↔ ∃ k, First M b u C k :=
      ⟨fun ⟨k, _, f⟩ => ⟨k, f⟩, fun ⟨k, f⟩ => ⟨k, inside k f.1, f⟩⟩
    simp only [iffs] at e
    have goal : bitsOld M F b u (plan M b u C y) y ≠ M.actual u y := by
      rw [value, follow]
      by_cases h : (∃ k, First M b u C k) ∨
          M.eqn u y (fun k _ => aim M b u C k) = M.actual u y
      · -- `y` is expected to be actual, and its bit is held off
        have o : Over M u (bitsOld M F b u (plan M b u C y))
            (bitsNew M F b u (plan M b u C y)) y := by
          refine ⟨changed, ?_⟩
          rw [bitsNew_eq M F b u (changed.imp fun _ h => h.1)]
          exact Model.solve_set _ (ite_eq_left (.inr ⟨rfl, h⟩))
        have actual : expected M u (bitsOld M F b u (plan M b u C y))
            (bitsNew M F b u (plan M b u C y)) y = M.actual u y := by
          rw [e]
          split
          · rfl
          · next n => exact h.resolve_left n
        rw [ite_eq_left o, group, ite_eq_left ⟨actual, chosen⟩]
        exact hb y
      · -- `y` changes by its old equation
        have o : ¬ Over M u (bitsOld M F b u (plan M b u C y))
            (bitsNew M F b u (plan M b u C y)) y := by
          refine bits_new M F b u (fun _ => ite_eq_right ?_)
          rintro (f | ⟨_, h'⟩)
          · exact yC f.1
          · exact h h'
        rw [ite_eq_right o, e, ite_eq_right (fun f => h (.inl f))]
        exact fun q => h (.inr q)
    exact fun q => goal (q.trans (act y))

end

end

/-! ## The theorems -/

/-- **One bit per variable is enough.** -/
theorem one_bit_enough : OneBitEnough := by
  intro U ι V M two F ch
  let b : U → (i : ι) → V i := fun u i => (two i (M.actual u i)).choose
  have hb : ∀ u i, b u i ≠ M.actual u i := fun u i => (two i (M.actual u i)).choose_spec
  have exact_family : ∀ u y (G : ι ⊕ Later M → Prop), ¬ G (.inl y) →
      (Passes (withBits M F b) u (Keeps (withBits M F b) u (.inl y)) G ↔
        F u y (fun i => G (.inl i))) := by
    intro u y G hy
    refine ⟨bits_sound u ch hy, fun f => ?_⟩
    refine passes_mono _ u _ ?_ (bits_complete u (fun i (h : G (.inl i) ∧ _) => h.2) ch (hb u)
      (ch.before u y _ f))
    rintro _ ⟨i, h, rfl⟩
    exact h.1
  refine ⟨withBits M F b, bits_refines M F b, fun i j => ?_, exact_family, ?_⟩
  · show M.rank i < M.rank j ↔ 2 * M.rank i + 1 < 2 * M.rank j + 1
    omega
  · rintro u y G h ⟨hy, p, least⟩ hG
    refine (least (fun k => G k ∧ k ≠ .inr h) (fun k hk => hk.1) ?_ _ hG).2 rfl
    refine (exact_family u y _ (fun h => hy h.1)).mpr ?_
    have same : (fun i => G (.inl i) ∧ (.inl i : ι ⊕ Later M) ≠ .inr h) = fun i => G (.inl i) :=
      funext fun i => propext ⟨fun h => h.1, fun h => ⟨h, nofun⟩⟩
    show F u y (fun i => G (.inl i) ∧ (.inl i : ι ⊕ Later M) ≠ .inr h)
    rw [same]
    exact (exact_family u y G hy).mp p

/-- The old members of the image of a group are its members. -/
theorem old_restrict {ι ν : Type} (C : ι → Prop) :
    (fun i => old (ν := ν) C (.inl i)) = C :=
  funext fun i => propext ⟨fun ⟨_, h, q⟩ => inl_inj _ _ q ▸ h, fun h => ⟨i, h, rfl⟩⟩

/-- **Total freedom, as one equivalence.** -/
theorem total_freedom : TotalFreedom := by
  intro U ι V M two F
  constructor
  · rintro ⟨keep, up, empty⟩
    have ch : Choice M (fun u y C => F u y (fun i => C i ∧ M.rank i < M.rank y)) := by
      constructor
      · rintro u y C hy ⟨d, budget, h⟩
        refine keep u y _ (fun i h => h.2) (passes_mono M u _ ?_ (passes_before M u y hy budget h))
        exact fun k hk => ⟨hk.1, hk.2.2⟩
      · exact fun u y C C' h => up u y _ _ (fun i h => h.2) (fun i hi => ⟨h i hi.1, hi.2⟩)
      · exact fun u y C => up u y _ _ (fun i h => h.2) (fun i hi => ⟨hi, hi.2⟩)
      · exact fun u y f => empty u y (up u y _ _ (fun _ => False.elim) (fun i hi => hi.1) f)
    obtain ⟨N, ref, _, passes, _⟩ := one_bit_enough U ι V M two _ ch
    refine ⟨Later M, _, N, ref, fun u y C before => ?_⟩
    have hy : ¬ old (ν := Later M) C (.inl y) := by
      rintro ⟨i, h, q⟩
      rw [inl_inj _ _ q] at h
      exact Nat.lt_irrefl _ (before y h)
    rw [passes u y _ hy, old_restrict]
    exact iff_of_eq (congrArg _ (funext fun i => propext ⟨fun h => h.1, fun h => ⟨h, before i h⟩⟩))
  · rintro ⟨ν, V', N, ref, passes⟩
    refine ⟨fun u y C before p => (passes u y C before).mp
      (passes_persists (W := Sum.elim V V') inl_inj N M ref u y C p), ?_, fun u y f => ?_⟩
    · intro u y C C' before sub f
      have p := (passes u y C (fun i h => before i (sub i h))).mpr f
      exact (passes u y C' before).mp (passes_mono N u _ (fun _ ⟨i, h, q⟩ => ⟨i, sub i h, q⟩) p)
    · have p := (passes u y _ (fun _ => False.elim)).mpr f
      exact passes_empty N u (Keeps N u (.inl y)) rfl
        (passes_mono N u _ (fun _ ⟨_, h, _⟩ => h) p)

end WhichStep.Structural
