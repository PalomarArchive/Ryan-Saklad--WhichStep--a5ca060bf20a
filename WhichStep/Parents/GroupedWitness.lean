module

public import Mathlib.InformationTheory.Hamming
public import WhichStep.Parents.ParentBisection
public import WhichStep.Parents.ParentCostStatement

/-! # Disjoint pairs for finding another pivotal input despite wrong reports

Rows are indexed by read, so repeated settings remain distinct reads. A collection of
pairs can be chosen using the reports alone. Each pair on which the true answers agree
charges a different wrong report. When every pattern occurs at least `2e+1` times, failure
to find `e+1` such pairs certifies that no pivotal input remains.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

variable {I J Y : Type*} {r e n : ℕ}

/-- Disjoint pairs of reads which have different reports and distinct settings that
agree on the inputs already certified. -/
structure RowWitnesses (rows : J → I → Bool) (y : J → Y) (R : Finset I) (n : ℕ) where
  left : Fin n ↪ J
  right : Fin n ↪ J
  separate : ∀ i j, left i ≠ right j
  distinct : ∀ i, rows (left i) ≠ rows (right i)
  agree : ∀ i, ∀ k ∈ R, rows (left i) k = rows (right i) k
  differ : ∀ i, y (left i) ≠ y (right i)

variable {rows : J → I → Bool} {y : J → Y} {R S : Finset I}

/-- Settings to try in the search, in the order supplied by the witnesses. -/
def RowWitnesses.pairs (w : RowWitnesses rows y R n) : List ((I → Bool) × (I → Bool)) :=
  List.ofFn fun i => (rows (w.left i), rows (w.right i))

variable [Fintype J] [DecidableEq Y]

/-- Every pair with identical true answers spends one of the errors on the list of reads. -/
theorem RowWitnesses.false_pairs (w : RowWitnesses rows y R n) (f : (I → Bool) → Y) :
    w.pairs.countP (fun z => decide (f z.1 = f z.2)) ≤ hammingDist y (f ∘ rows) := by
  let charge (i : Fin n) := if y (w.left i) = f (rows (w.left i)) then w.right i else w.left i
  have inj : Function.Injective charge := by
    intro i j eq
    unfold charge at eq
    split_ifs at eq
    · exact w.right.injective eq
    · exact (w.separate j i eq.symm).elim
    · exact (w.separate i j eq).elim
    · exact w.left.injective eq
  rw [pairs, List.countP_ofFn, hammingDist]
  refine card_le_card_of_injOn charge ?_ inj.injOn
  intro i hi
  have same : f (rows (w.left i)) = f (rows (w.right i)) :=
    of_decide_eq_true (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold charge
  split
  · next h => exact fun eq => w.differ i (h.trans (same.trans eq.symm))
  · next h => exact h

private theorem truthful_copies {f : (I → Bool) → Y} {A : Finset I} (x : I → Bool)
    (hits : n + hammingDist y (f ∘ rows) ≤ #{j | view A (rows j) = view A x})
    (dep : DependsOn f (A : Set I)) :
    ∃ l : Fin n ↪ J, ∀ i, view A (rows (l i)) = view A x ∧ y (l i) = f x := by
  classical
  let D := univ.filter fun j => y j ≠ f (rows j)
  let X := univ.filter fun j => view A (rows j) = view A x
  change n + #D ≤ #X at hits
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := ↥(X \ D)) (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact le_trans (by omega) (le_card_sdiff D X))
  refine ⟨u.trans (Function.Embedding.subtype _), fun i => ?_⟩
  have m := mem_sdiff.mp (u i).2
  have h := (mem_filter.mp m.1).2
  have good : y (u i) = f (rows (u i)) :=
    Classical.byContradiction fun ne => m.2 (mem_filter.mpr ⟨mem_univ _, ne⟩)
  exact ⟨h, good.trans (dep fun j hj => congrFun h ⟨j, hj⟩)⟩

variable [Fintype I] [DecidableEq I]

/-- Disjoint reported differences exist exactly while some input is missing.
Only `2e+1` copies per pattern are needed, allowing up to `e` erroneous reads anywhere. -/
theorem rowWitnesses_iff {f : (I → Bool) → Y} (hd : r ≤ Fintype.card I)
    (cover : ∀ A : Finset I, #A = r → ∀ p : A → Bool, 2 * e + 1 ≤ #{j | view A (rows j) = p})
    (hs : #S ≤ r) (fs : ∀ i, i ∈ S ↔ Pivotal f i)
    (sub : R ⊆ S) (errs : hammingDist y (f ∘ rows) ≤ e) :
    Nonempty (RowWitnesses rows y R (e + 1)) ↔ R ≠ S := by
  constructor
  · rintro ⟨w⟩ rfl
    have dep := (dependsOn_iff_pivotal f R).mpr fun i => (fs i).mpr
    have tooMany := (w.false_pairs f).trans errs
    have all (i) : f (rows (w.left i)) = f (rows (w.right i)) := dep (w.agree i)
    simp [RowWitnesses.pairs, all] at tooMany
  · intro ne
    obtain ⟨k, hk, out⟩ := not_subset.mp (show ¬ S ⊆ R from fun h => ne (sub.antisymm h))
    obtain ⟨A, inc, size⟩ := exists_superset_card_eq hs hd
    have dep := (dependsOn_iff_pivotal f A).mpr fun i h => inc ((fs i).mpr h)
    have piv := (fs k).mp hk
    unfold Pivotal DependsOn at piv
    push Not at piv
    obtain ⟨x, z, same, diff⟩ := piv
    have copies (x : I → Bool) := truthful_copies (rows := rows) (y := y) (n := e + 1) x
      (le_trans (by omega) (cover A size (view A x))) dep
    obtain ⟨l, hl⟩ := copies x
    obtain ⟨u, hu⟩ := copies z
    have cross (i j) : rows (l i) ≠ rows (u j) := by
      intro eq
      apply diff
      apply dep
      intro b hb
      exact (congrFun (hl i).1 ⟨b, hb⟩).symm.trans
        ((congrFun eq b).trans (congrFun (hu j).1 ⟨b, hb⟩))
    refine ⟨⟨l, u, fun i j h => cross i j (congrArg rows h), fun i => cross i i, ?_, ?_⟩⟩
    · intro i b hb
      have bk : b ≠ k := fun h => out (h ▸ hb)
      exact (congrFun (hl i).1 ⟨b, inc (sub hb)⟩).trans
        ((same b bk).trans (congrFun (hu i).1 ⟨b, inc (sub hb)⟩).symm)
    · intro i
      rw [(hl i).2, (hu i).2]
      exact diff

/-- From the reports alone choose the next list of starting pairs. The list is empty
when all pivotal inputs are known. Otherwise it has more pairs than there can be errors. -/
theorem noisy_roots (rows : J → I → Bool) (hd : r ≤ Fintype.card I)
    (cover : ∀ A : Finset I, #A = r → ∀ p : A → Bool, 2 * (e + 1) ≤ #{j | view A (rows j) = p}) :
    ∃ plan : (J → Y) → Finset I → List ((I → Bool) × (I → Bool)),
      ∀ (f : (I → Bool) → Y) (S : Finset I), #S ≤ r → (∀ i, i ∈ S ↔ Pivotal f i) →
      ∀ (y : J → Y) (R : Finset I), R ⊆ S → hammingDist y (f ∘ rows) ≤ e →
      (R = S ∧ plan y R = []) ∨ ((plan y R).length = e + 1 ∧
        (∀ z ∈ plan y R, z.1 ≠ z.2 ∧ ∀ i ∈ R, z.1 i = z.2 i) ∧
        (plan y R).countP (fun z => decide (f z.1 = f z.2)) ≤ hammingDist y (f ∘ rows)) := by
  classical
  refine ⟨fun y R => if h : Nonempty (RowWitnesses rows y R (e + 1)) then
    (Classical.choice h).pairs else [], ?_⟩
  intro f S hs fs y R sub errs
  have iff := rowWitnesses_iff hd (fun A size p => le_trans (by omega) (cover A size p))
    hs fs sub errs
  dsimp only
  split
  · next h =>
    let w := Classical.choice h
    refine Or.inr ⟨List.length_ofFn, ?_, w.false_pairs f⟩
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨w.distinct i, w.agree i⟩
  · next h => exact Or.inl ⟨Classical.byContradiction fun ne => h (iff.mpr ne), rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- Reading two copies doubles every pattern count, including repeated settings. -/
theorem duplicate_cover (xs : List (I → Bool))
    (cover : ∀ A : Finset I, #A = r → ∀ p : A → Bool, e + 1 ≤ (xs.map (view A)).count p) :
    ∃ rows : Fin (2 * xs.length) → I → Bool,
      ∀ A : Finset I, #A = r → ∀ p : A → Bool, 2 * (e + 1) ≤ #{j | view A (rows j) = p} := by
  rw [two_mul, ← List.length_append]
  refine ⟨List.get (xs ++ xs), ?_⟩
  intro A size p
  rw [← List.count_ofFn, List.ofFn_comp' _ (view A), List.ofFn_get,
    List.map_append, List.count_append]
  have := cover A size p
  omega

end WhichStep.Parents
