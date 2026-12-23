module

public import WhichStep.Joint.PassPropagateStatement
public import WhichStep.Joint.QuantilePass

/-! # The set of starts after steps that cannot vary

Each reachable history has one ancestor at the earlier depth. Propagation therefore
commutes with unions. When no intervening step can vary, every posterior row of
positive probability leads to the same set of starts, so we may skip the intervening
steps when computing the success probability.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence

variable {V : Type} [Fintype V] {T n u : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {D : Finset (Fin T)} {A B : Finset (Fin n → V)}

theorem mem_propagate {y : Fin u → V} : y ∈ propagate K s D u B ↔ n ≤ u ∧
    (∃ x ∈ B, ∀ (i : Fin n) (hi : i.val < u), y ⟨i, hi⟩ = x i) ∧
    ∀ (i : Fin T), n ≤ i.val → ∀ hi : i.val < u,
      i ∈ D ∨ y ⟨i, hi⟩ = s i ∨ Allowed K s ((List.ofFn y).take i) (y ⟨i, hi⟩) := by
  simp [propagate]

/-- Every start can be extended by holding the remaining tokens at the record. -/
theorem propagate_nonempty (hnu : n ≤ u) (hu : u ≤ T) (ne : B.Nonempty) :
    (propagate K s D u B).Nonempty := by
  obtain ⟨x, hx⟩ := ne
  let y := fun j : Fin u =>
    if h : j.val < n then x ⟨j, h⟩ else s ⟨j, j.isLt.trans_le hu⟩
  refine ⟨y, mem_propagate.mpr ⟨hnu, ⟨x, hx, fun i _ => ?_⟩, fun i le _ => ?_⟩⟩
  · simp [y]
  · exact .inr (.inl (by simp [y, Nat.not_lt_of_le le]))

/-- A larger set of starts can only give more continuations. -/
theorem propagate_mono (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) (u : ℕ)
    (sub : A ⊆ B) : propagate K s D u A ⊆ propagate K s D u B := by
  intro y hy
  obtain ⟨le, ⟨x, hx, past⟩, path⟩ := mem_propagate.mp hy
  exact mem_propagate.mpr ⟨le, ⟨x, sub hx, past⟩, path⟩

open Classical in
/-- A union of starting sets can be propagated one set at a time. -/
theorem propagate_biUnion {ι : Type*} (K : TokenKernel V) (s : Fin T → V)
    (D : Finset (Fin T)) (u : ℕ) (S : Finset ι) (f : ι → Finset (Fin n → V)) :
    propagate K s D u (S.biUnion f) = S.biUnion fun i => propagate K s D u (f i) := by
  ext y
  rw [Finset.mem_biUnion]
  constructor
  · intro hy
    obtain ⟨le, ⟨x, hx, past⟩, path⟩ := mem_propagate.mp hy
    obtain ⟨i, hi, mem⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, hi, mem_propagate.mpr ⟨le, ⟨x, mem, past⟩, path⟩⟩
  · rintro ⟨i, hi, hy⟩
    exact propagate_mono K s D u (fun x hx => Finset.mem_biUnion.mpr ⟨i, hi, hx⟩) hy

open Classical in
/-- Separate the first answer from all later continuations. Unreachable histories
contribute no term to the union, and at every other history only its own answer matters. -/
theorem propagate_nextStarts (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T))
    (r : Fin T) (u : ℕ) (z : StepRow V r) (B : Finset (Fin r → V)) :
    propagate K s D u (nextStarts s D r z B) =
      Finset.univ.biUnion fun h => if h ∈ B then
        propagate K s D u (nextStarts s D r (fun _ => z h) {h}) else ∅ := by
  have eq : nextStarts s D r z B =
      B.biUnion fun h => nextStarts s D r (fun _ => z h) {h} := by
    ext y
    simp only [mem_nextStarts, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left]
  rw [eq, propagate_biUnion]
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hh, hy⟩
    exact ⟨h, by simpa only [ite_eq_left hh] using hy⟩
  · rintro ⟨h, hy⟩
    split_ifs at hy with hh
    · exact ⟨h, hh, hy⟩
    · exact (Finset.notMem_empty _ hy).elim

@[simp] theorem propagate_self (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T))
    (B : Finset (Fin n → V)) : propagate K s D n B = B := by
  ext y
  rw [mem_propagate]
  constructor
  · rintro ⟨-, ⟨x, hx, past⟩, -⟩
    have eq : y = x := funext fun i => past i i.isLt
    exact eq.symm ▸ hx
  · exact fun hy => ⟨le_rfl, ⟨y, hy, fun _ _ => rfl⟩, fun _ h h' => (h'.not_ge h).elim⟩

/-- At a fixed step all supported answer rows give the same continuation. -/
theorem nextStarts_propagate {r : Fin T} (le : n ≤ r.val) (fixed : ¬ Varies K s D r)
    {z : StepRow V r} (supported : ∀ x, Allowed K s (List.ofFn x) (z x)) :
    nextStarts s D r z (propagate K s D r.val B) = propagate K s D (r.val + 1) B := by
  ext y
  rw [mem_nextStarts, mem_propagate]
  have early (x : Fin r → V) (a : V) (i : ℕ) (lt : i < r.val) :
      (Fin.snoc (α := fun _ => V) x a : Fin (r + 1) → V) ⟨i, by omega⟩ = x ⟨i, lt⟩ ∧
        (List.ofFn (Fin.snoc (α := fun _ => V) x a)).take i = (List.ofFn x).take i := by
    refine ⟨by simp [Fin.snoc, lt], ?_⟩
    rw [Frequency.ofFn_snoc, List.take_append_of_le_length (by simpa using lt.le)]
  have last (x : Fin r → V) (a : V) :
      (Fin.snoc (α := fun _ => V) x a : Fin (r + 1) → V) ⟨r, by omega⟩ = a ∧
        (List.ofFn (Fin.snoc (α := fun _ => V) x a)).take r = List.ofFn x := by
    refine ⟨by simp [Fin.snoc], ?_⟩
    rw [Frequency.ofFn_snoc, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  constructor
  · rintro ⟨x, hx, a, how, rfl⟩
    obtain ⟨-, ⟨v, hv, past⟩, path⟩ := mem_propagate.mp hx
    refine ⟨by omega, ⟨v, hv, fun i _ => ?_⟩, fun i h lt => ?_⟩
    · exact (early x a i (i.isLt.trans_le le)).1.trans (past i _)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with before | same
      · rw [(early x a i before).1, (early x a i before).2]
        exact path i h before
      · obtain rfl : i = r := Fin.ext same
        rw [(last x a).1, (last x a).2]
        rcases how with h | h | rfl
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (supported x))
  · rintro ⟨-, start, path⟩
    obtain ⟨x, a, rfl⟩ : ∃ (x : Fin r → V) (a : V), Fin.snoc (α := fun _ => V) x a = y :=
      ⟨Fin.init y, y (Fin.last r), Fin.snoc_init_self y⟩
    obtain ⟨v, hv, past⟩ := start
    refine ⟨x, mem_propagate.mpr ⟨le, ⟨v, hv, fun i lt => ?_⟩, fun i h lt => ?_⟩, a, ?_, rfl⟩
    · exact (early x a i lt).1.symm.trans (past i (Nat.lt_succ_of_lt lt))
    · have := path i h (Nat.lt_succ_of_lt lt)
      rwa [(early x a i lt).1, (early x a i lt).2] at this
    · have := path r le (Nat.lt_succ_self _)
      rw [(last x a).1, (last x a).2] at this
      by_cases mem : r ∈ D
      · exact .inl mem
      · refine .inr ((this.resolve_left mem).imp_right fun ok => ?_)
        exact Quantile.allowed_unique mem fixed List.length_ofFn ok (supported x)

/-- The success probability from a set of starts equals that from its propagation through
any number of steps that cannot vary, for every choice of independent posterior rows. -/
theorem successVector_propagate {g : List V → Bool} {q : (r : Fin T) → StepRow V r → ℝ}
    (hs : Observed K s) (hq : ∀ i, PosteriorRow K s i (q i)) (hnu : n ≤ u) (hu : u ≤ T)
    (fixed : ∀ i : Fin T, n ≤ i.val → i.val < u → ¬ Varies K s D i)
    (B : Finset (Fin n → V)) :
    successVector s g D q n B = successVector s g D q u (propagate K s D u B) := by
  classical
  induction u, hnu using Nat.le_induction with
  | base => rw [propagate_self]
  | succ u le ih =>
    let r : Fin T := ⟨u, hu⟩
    rw [ih (by omega) fun i h lt => fixed i h (Nat.lt_succ_of_lt lt)]
    change successVector s g D q r.val _ = successVector s g D q (r.val + 1) _
    rw [successVector_step r (hq r).law, stepBack,
      ← one_mul (successVector s g D q (r.val + 1) _), ← (hq r).law.sum_eq_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases zero : q r z = 0
    · rw [zero, zero_mul, zero_mul]
    · rw [nextStarts_propagate le (fixed r le (Nat.lt_succ_self u))
        fun x => allowed_row hs (hq r) zero x]

end WhichStep.Joint
