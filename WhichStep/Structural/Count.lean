module

public import WhichStep.Structural.CountStatement
public import WhichStep.Structural.Fix
public import WhichStep.Structural.Layer

/-! # How many added variables freedom needs

All variables of `allOff n` are off, whatever is done to the others. The groups chosen for a
variable are those that contain the variable just before it (`justBefore`).

In a refinement with these passing groups each variable passes for the next one. So the old
variables keep their order. If no added variable came between two neighbours, then changing the
first one and holding other variables would not do more to the second one than changing the
first one alone (`needs_between`). This does nothing. So there is an added variable in each of
the `n - 1` gaps, and these variables are different (`count_needed`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-- All variables are off, whatever is done to the others. -/
def allOff (n : Nat) : Model Unit (Fin n) (fun _ => Bool) where
  rank i := i.val
  eqn _ _ _ := false

/-- The groups chosen for `j` are those that contain the variable just before `j`. -/
def justBefore (n : Nat) : Unit → Fin n → (Fin n → Prop) → Prop :=
  fun _ j C => ∃ i, C i ∧ i.val + 1 = j.val

/-- In `allOff`, every variable is off. -/
theorem allOff_actual (n : Nat) (i : Fin n) : (allOff n).actual () i = false :=
  (allOff n).solve_free rfl

/-- In `allOff`, no group passes for a variable outside it. -/
theorem allOff_none {n : Nat} {y : Fin n} {C : Fin n → Prop} (hy : ¬ C y) :
    ¬ Passes (allOff n) () (Keeps (allOff n) () y) C := by
  rintro ⟨d, budget, h⟩
  refine h ?_
  rcases budget y with c | c | c
  · exact absurd c hy
  · exact ((allOff n).solve_free c).trans (allOff_actual n y).symm
  · exact Model.solve_set _ c

/-- The choice is permitted. -/
theorem justBefore_choice (n : Nat) : Choice (allOff n) (justBefore n) where
  keep _ _ _ hy p := absurd p (allOff_none hy)
  up _ _ _ _ h := fun ⟨i, hi, e⟩ => ⟨i, h i hi, e⟩
  before _ y _ := fun ⟨i, hi, e⟩ => ⟨i, ⟨hi, show i.val < y.val by omega⟩, e⟩
  empty _ _ := fun ⟨_, h, _⟩ => h

section

variable {U ι ν : Type} {V : ι → Type} {V' : ν → Type}

/-- **Without an added variable in between, holding does not help.** The old variable `x`
passes alone for `y` in a refinement. No variable of the refinement comes strictly between them.
Then some value of `x` alone changes `y`. -/
theorem needs_between {N : Model U (ι ⊕ ν) (Sum.elim V V')} {u : U} {x y : ι} (xy : x ≠ y)
    (gap : ∀ k, N.rank k ≤ N.rank (.inl x) ∨ N.rank (.inl y) ≤ N.rank k)
    (p : Passes N u (Keeps N u (.inl y)) (fun k => k = .inl x)) :
    ∃ v, N.solve u (setOne (.inl x) v) (.inl y) ≠ N.actual u (.inl y) := by
  obtain ⟨d, budget, h⟩ := p
  have yx : (.inl y : ι ⊕ ν) ≠ .inl x := inl_ne_inl xy.symm
  have free : d (.inl y) = none := by
    rcases budget (.inl y) with c | c | c
    · exact absurd c yx
    · exact c
    · exact absurd (Model.solve_set _ c) h
  -- variables not after `x` do not depend on what is done to `x`
  have early : ∀ d', (∀ k, k ≠ .inl x → d' k = none ∨ d' k = some (N.actual u k)) →
      ∀ k, k ≠ .inl x → N.rank k ≤ N.rank (.inl x) → N.solve u d' k = N.actual u k := by
    intro d' hd k hk l
    refine N.hold u (fun _ => none) d' (fun k => k ≠ .inl x ∧ N.rank k ≤ N.rank (.inl x))
      ?_ (fun i hi => hd i hi.1) k ⟨hk, l⟩
    rintro i j ⟨_, li⟩ lj
    exact ⟨fun q => by subst q; omega, by omega⟩
  refine ⟨N.solve u d (.inl x), fun q => h (Eq.trans ?_ q)⟩
  show N.solve u d (.inl y) = _
  rw [N.solve_free free, N.solve_free (also_other _ _ yx)]
  congr 1
  funext k l
  by_cases hk : k = .inl x
  · subst hk
    exact (N.solve_set (also_same _ _ _)).symm
  · have lk : N.rank k ≤ N.rank (.inl x) := (gap k).resolve_right (by omega)
    rw [early d (fun k hk => (budget k).resolve_left hk) k hk lk,
      early _ (fun k hk => .inl (also_other _ _ hk)) k hk lk]

end

/-- **`n - 1` added variables can be needed.** -/
theorem count_needed : CountNeeded := by
  intro n
  refine ⟨allOff n, justBefore n, fun _ => rfl, justBefore_choice n, ?_⟩
  intro ν V' N ref passes
  -- each variable passes alone for the next one
  have pass : ∀ i j : Fin n, i.val + 1 = j.val →
      Passes N () (Keeps N () (.inl j)) (fun k => k = .inl i) := by
    intro i j e
    have p := (passes j (fun k => k = i) (fun k hk => by
      subst hk
      exact show k.val < j.val by omega)).mpr ⟨i, rfl, e⟩
    exact passes_mono N () _ (fun k ⟨m, h, q⟩ => by rw [← q, h]) p
  -- so the old variables keep their order
  have next : ∀ i j : Fin n, i.val + 1 = j.val → N.rank (.inl i) < N.rank (.inl j) := by
    intro i j e
    have ne : (.inl j : Fin n ⊕ ν) ≠ .inl i :=
      inl_ne_inl (fun q => by rw [q] at e; omega)
    obtain ⟨d, budget, h⟩ := pass i j e
    have p := passes_before N () (.inl j) (C := fun k => k = .inl i) ne budget h
    refine Classical.byContradiction fun l => passes_empty N () (Keeps N () (.inl j)) rfl
      (passes_mono N () _ ?_ p)
    rintro k ⟨rfl, _, lk⟩
    exact l lk
  have order : ∀ m (i j : Fin n), j.val = i.val + 1 + m → N.rank (.inl i) < N.rank (.inl j) := by
    intro m
    induction m with
    | zero => exact fun i j e => next i j e.symm
    | succ m ih =>
      intro i j e
      have l : i.val + 1 + m < n := by have := j.isLt; omega
      exact Nat.lt_trans (ih i ⟨_, l⟩ rfl) (next ⟨_, l⟩ j (show i.val + 1 + m + 1 = j.val by omega))
  have mono : ∀ i j : Fin n, i.val < j.val → N.rank (.inl i) < N.rank (.inl j) :=
    fun i j l => order (j.val - i.val - 1) i j (by omega)
  -- there is an added variable in each gap
  have between : ∀ k : Fin (n - 1), ∃ h : ν,
      N.rank (.inl ⟨k.val, by omega⟩) < N.rank (.inr h) ∧
        N.rank (.inr h) < N.rank (.inl ⟨k.val + 1, by omega⟩) := by
    intro k
    refine Classical.byContradiction fun none_between => ?_
    let i : Fin n := ⟨k.val, by omega⟩
    let j : Fin n := ⟨k.val + 1, by omega⟩
    have ij : i ≠ j := fun q => by
      have := congrArg Fin.val q
      exact absurd (show k.val = k.val + 1 from this) (by omega)
    have gap : ∀ l, N.rank l ≤ N.rank (.inl i) ∨ N.rank (.inl j) ≤ N.rank l := by
      rintro (m | a)
      · rcases Nat.lt_or_ge i.val m.val with q | q
        · right
          rcases Nat.lt_or_eq_of_le (show j.val ≤ m.val from q) with q | q
          · exact Nat.le_of_lt (mono j m q)
          · exact Nat.le_of_eq (congrArg (fun m => N.rank (.inl m)) (Fin.ext q))
        · left
          rcases Nat.lt_or_eq_of_le q with q | q
          · exact Nat.le_of_lt (mono m i q)
          · exact Nat.le_of_eq (congrArg (fun m => N.rank (.inl m)) (Fin.ext q))
      · rcases Nat.lt_or_ge (N.rank (.inl i)) (N.rank (.inr a)) with q | q
        · rcases Nat.lt_or_ge (N.rank (.inr a)) (N.rank (.inl j)) with q' | q'
          · exact absurd ⟨a, q, q'⟩ none_between
          · exact .inr q'
        · exact .inl q
    obtain ⟨v, h⟩ := needs_between ij gap (pass i j rfl)
    refine h ((ref.setOne inl_inj () i v j).trans (Eq.trans ?_ (ref.actual () j).symm))
    exact ((allOff n).solve_free (also_other _ _ ij.symm)).trans (allOff_actual n j).symm
  -- added variables in different gaps are different
  refine ⟨fun k => (between k).choose, ?_⟩
  have apart : ∀ k l : Fin (n - 1), k.val < l.val → (between k).choose ≠ (between l).choose := by
    intro k l lt q
    have a := (between k).choose_spec.2
    have b := (between l).choose_spec.1
    rw [q] at a
    have c : N.rank (.inl ⟨k.val + 1, by omega⟩) ≤ N.rank (.inl ⟨l.val, by omega⟩) := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with r | r
      · exact Nat.le_of_lt (mono ⟨k.val + 1, by omega⟩ ⟨l.val, by omega⟩ r)
      · exact Nat.le_of_eq (congrArg (fun m => N.rank (.inl m)) (Fin.ext r))
    omega
  intro k l q
  rcases Nat.lt_trichotomy k.val l.val with h | h | h
  · exact absurd q (apart k l h)
  · exact Fin.ext h
  · exact absurd q.symm (apart l k h)

end WhichStep.Structural
