module

public import WhichStep.Basic.Probability2
public import WhichStep.Parents.GroupedReadStatement
public import WhichStep.Parents.ParentLowerBounds

/-! # How many wrong answers a list of reads can tolerate

On any fixed list of settings the exact criterion is the Hamming separation of tables with
different sets of pivotal inputs. This forces every pattern on any `r` columns to occur
at least `2e + 1` times. For the full table the bound is attained. A pivotal input missing
from the other table forces a disagreement at every setting of the remaining free inputs.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

variable {I J Y : Type*} [Fintype J] [DecidableEq Y]
  {rows : J → I → Bool} {r e : ℕ}

private theorem shared_read {x y : J → Y} (h : hammingDist x y ≤ 2 * e) :
    ∃ z : J → Y, hammingDist z x ≤ e ∧ hammingDist z y ≤ e := by
  classical
  let D := univ.filter (fun j => x j ≠ y j)
  change #D ≤ 2 * e at h
  obtain ⟨B, sub, size⟩ := exists_subset_card_eq (min_le_right e #D)
  let z := fun j => if j ∈ B then y j else x j
  refine ⟨z, le_trans (card_le_card (t := B) ?_) (by omega),
    le_trans (card_le_card (t := D \ B) ?_) (by rw [card_sdiff_of_subset sub]; omega)⟩
  · intro j hj
    by_contra outside
    exact (mem_filter.mp hj).2 (ite_eq_right outside)
  · intro j hj
    have diff := (mem_filter.mp hj).2
    have outside : j ∉ B := fun inside => diff (ite_eq_left inside)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, outside⟩
    exact fun eq => diff ((ite_eq_right outside).trans eq)

/-- The exact criterion for any list of legal settings, with any number of repeats. -/
theorem readCorrects_iff : ReadCorrects Y rows r e ↔ ReadSeparates Y rows r e := by
  classical
  constructor
  · rintro ⟨decode, ok⟩ f g S T hs ht fs gt ne
    by_contra! close
    obtain ⟨z, hf, hg⟩ := shared_read close
    exact ne ((ok f S hs fs z hf).symm.trans (ok g T ht gt z hg))
  · intro sep
    let fits (y : J → Y) (S : Finset I) := ∃ f : (I → Bool) → Y, #S ≤ r ∧
      (∀ i, i ∈ S ↔ Pivotal f i) ∧ hammingDist y (f ∘ rows) ≤ e
    refine ⟨fun y => if h : ∃ S, fits y S then h.choose else ∅, ?_⟩
    intro f S hs fs y hf
    have h : ∃ S, fits y S := ⟨S, f, hs, fs, hf⟩
    simp only [dite_eq_left h]
    obtain ⟨g, ht, gt, hg⟩ := h.choose_spec
    by_contra ne
    have lower := sep g f _ _ ht hs gt fs ne
    have upper := hammingDist_triangle_left (g ∘ rows) (f ∘ rows) y
    omega

variable [Fintype I] [DecidableEq I]

/-- Every pattern on each nonempty set of at most `r` columns must be read at least `2e+1`
times. Otherwise a table singling out this pattern can mimic a constant table. -/
theorem ReadCorrects.pattern [Nontrivial Y] (h : ReadCorrects Y rows r e)
    (A : Finset I) (ha : A.Nonempty) (size : #A ≤ r) (p : A → Bool) :
    2 * e < #{j | view A (rows j) = p} := by
  obtain ⟨a, b, ne⟩ := exists_pair_ne Y
  obtain ⟨x, rfl⟩ := view_surjective A p
  let f := fun u => if view A u = view A x then a else b
  have fs : ∀ i, i ∈ A ↔ Pivotal f i := by
    intro i
    constructor
    · intro hi
      rw [pivotal_iff_essential]
      refine ⟨x, !(x i), ?_⟩
      have diff : view A (Function.update x i (!(x i))) ≠ view A x := fun eq => by
        have := congrFun eq ⟨i, hi⟩
        simp at this
      simp [f, diff, ne.symm]
    · refine (dependsOn_iff_pivotal f A).mp ?_ i
      intro u v agree
      have : view A u = view A v := funext fun j => agree j.1 j.2
      simp [f, this]
  have gt : ∀ i, i ∈ (∅ : Finset I) ↔ Pivotal (fun _ => b) i := by
    intro i
    exact iff_of_false (notMem_empty _) fun pivot => pivot (by intro x y _; rfl)
  have lower := readCorrects_iff.mp h f (fun _ => b) A ∅ size (by simp) fs gt ha.ne_empty
  simpa [hammingDist, f, ne] using lower

/-- A fixed list on one unit needs at least `(2e+1) 2^r` rows even for binary answers. -/
theorem ReadCorrects.rows_least [Nontrivial Y] (h : ReadCorrects Y rows r e)
    (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) :
    2 ^ r * (2 * e + 1) ≤ Fintype.card J := by
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using hd)
  have pt := h.pattern A (card_pos.mp (by omega)) ha.le
  have lower : (∑ _p : A → Bool, (2 * e + 1)) ≤ ∑ p, #{j | view A (rows j) = p} :=
    sum_le_sum fun p _ => pt p
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun j => view A (rows j))] at lower
  simpa [Fintype.card_fun, ha] using lower

/-- One pivotal input absent from the second table forces a disagreement for each setting
of the columns outside the first table's set of inputs. -/
theorem read_distance {f g : (I → Bool) → Y} {A : Finset I} {i : I}
    (dep : DependsOn f (A : Set I)) (hf : Pivotal f i) (hg : ¬ Pivotal g i) :
    2 ^ (Fintype.card I - #A) ≤ hammingDist f g := by
  classical
  have hi := (dependsOn_iff_pivotal _ _).mp dep i hf
  have other : DependsOn g ({i} : Set I)ᶜ := not_not.mp hg
  obtain ⟨x, b, diff⟩ := (pivotal_iff_essential f i).mp hf
  let D := univ.filter fun u => f u ≠ g u
  have all : univ ⊆ D.image (view Aᶜ) := by
    intro p _
    obtain ⟨y, rfl⟩ := view_surjective _ p
    let z := fun j => if j ∈ A then x j else y j
    let z' := Function.update z i b
    have first : f z = f x := dep fun j hj => ite_eq_left (show j ∈ A from hj)
    have second : f z' = f (Function.update x i b) := by
      apply dep
      intro j hj
      by_cases eq : j = i
      · simp [z', eq]
      · simp [z', z, eq, show j ∈ A from hj]
    have same : g z' = g z := other fun j hj => Function.update_of_ne (show j ≠ i from hj) b z
    have visible : view Aᶜ z = view Aᶜ y := funext fun j => ite_eq_right (mem_compl.mp j.2)
    by_cases ne : f z ≠ g z
    · exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, ne⟩, visible⟩
    · have neq : f z' ≠ g z' := by
        rw [same, ← not_not.mp ne, first, second]
        exact diff
      refine mem_image.mpr ⟨z', mem_filter.mpr ⟨mem_univ _, neq⟩, Eq.trans ?_ visible⟩
      exact funext fun j => Function.update_of_ne (fun h : j.1 = i =>
        mem_compl.mp j.2 (h.symm ▸ hi)) b z
  have le := (card_le_card all).trans card_image_le
  simpa [Fintype.card_fun, D, hammingDist] using le

private theorem pivotal_distance {f g : (I → Bool) → Y} {S T : Finset I}
    (hs : #S ≤ r) (ht : #T ≤ r) (fs : ∀ i, i ∈ S ↔ Pivotal f i)
    (gt : ∀ i, i ∈ T ↔ Pivotal g i) (ne : S ≠ T) :
    2 ^ (Fintype.card I - r) ≤ hammingDist f g := by
  by_cases sub : S ⊆ T
  · have rev : ¬ T ⊆ S := fun other => ne (sub.antisymm other)
    obtain ⟨i, hi, outside⟩ := not_subset.mp rev
    rw [hammingDist_comm]
    refine le_trans ?_ (read_distance
      ((dependsOn_iff_pivotal g T).mpr fun k => (gt k).mpr) ((gt i).mp hi)
      (fun h => outside ((fs i).mpr h)))
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · obtain ⟨i, hi, outside⟩ := not_subset.mp sub
    refine le_trans ?_ (read_distance
      ((dependsOn_iff_pivotal f S).mpr fun k => (fs k).mpr) ((fs i).mp hi)
      (fun h => outside ((gt i).mpr h)))
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every setting unavailable to the experimenter costs at most one disagreement. Each
wrong answer can cost two, since either of the two candidate tables might be true. -/
theorem readCorrects_of_missing (Y : Type*) [DecidableEq Y]
    (small : 2 * e + #(univ \ univ.image rows) < 2 ^ (Fintype.card I - r)) :
    ReadCorrects Y rows r e := by
  apply readCorrects_iff.mpr
  intro f g S T hs ht fs gt ne
  let D := univ.filter fun j => f (rows j) ≠ g (rows j)
  let M := univ \ univ.image rows
  have cover : univ.filter (fun x => f x ≠ g x) ⊆ D.image rows ∪ M := by
    intro x hx
    by_cases present : x ∈ univ.image rows
    · obtain ⟨j, _, rfl⟩ := mem_image.mp present
      exact mem_union_left _ (mem_image_of_mem rows (mem_filter.mpr ⟨mem_univ j,
        (mem_filter.mp hx).2⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ x, present⟩)
  have bound : hammingDist f g ≤ #D + #M :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  exact Nat.lt_of_add_lt_add_right
    ((small.trans_le (pivotal_distance hs ht fs gt ne)).trans_le bound)

/-- **Worst-case unavailable settings.** For every known set of at most `m` unavailable
settings, one read at every other setting tolerates `e` wrong answers exactly in this range.
For necessity, the missing settings can all lie inside one pattern cell. -/
theorem readCorrects_all_deletions (Y : Type*) [DecidableEq Y] [Nontrivial Y]
    (e m : ℕ) (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) :
    (∀ B : Finset (I → Bool), #B ≤ m → ReadCorrects Y (fun x : ↥(Bᶜ) => x.val) r e) ↔
      2 * e + m < 2 ^ (Fintype.card I - r) := by
  constructor
  · intro ok
    obtain ⟨A, _, ha⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using hd)
    let p := fun _ : A => false
    let P := univ.filter fun x => view A x = p
    have upper : #P ≤ 2 ^ (Fintype.card I - r) := by
      have inj : Set.InjOn (view Aᶜ) ↑P := by
        intro x hx y hy eq
        funext i
        by_cases hi : i ∈ A
        · exact congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) ⟨i, hi⟩
        · exact congrFun eq ⟨i, mem_compl.mpr hi⟩
      rw [← card_image_of_injOn inj]
      simpa [Fintype.card_fun, ha] using card_le_univ (P.image (view Aᶜ))
    obtain ⟨B, sub, size⟩ := exists_subset_card_eq (min_le_right m #P)
    have lower := (ok B (size.le.trans (min_le_left _ _))).pattern A
      (card_pos.mp (by omega)) ha.le p
    let D := univ.filter fun x : ↥(Bᶜ) => view A x.val = p
    have incl : D.image Subtype.val ⊆ P \ B := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, mem_compl.mp y.2⟩
    have bound := card_le_card incl
    rw [card_image_of_injective _ Subtype.val_injective, card_sdiff_of_subset sub] at bound
    change 2 * e < #D at lower
    omega
  · intro small B size
    apply readCorrects_of_missing
    have sub : univ \ univ.image (fun x : ↥(Bᶜ) => x.val) ⊆ B := by
      intro x hx
      by_contra h
      exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨⟨x, mem_compl.mpr h⟩, mem_univ _, rfl⟩)
    exact lt_of_le_of_lt (Nat.add_le_add_left ((card_le_card sub).trans size) _) small

open Basic.Probability

/-- Use the same list on each of `n` independent units and take the union of their decoded
pivotal sets. The error bound allows arbitrary joint corruption of the answers up to the
budget on each unit. A parent is missed only when it matters on none of the drawn units. -/
theorem ReadCorrects.population (h : ReadCorrects Y rows r e) (n : ℕ) :
    ∃ recover : (Fin n → J → Y) → Finset I,
      ∀ {U : Type*} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S : Finset I} {γ : ℝ},
      IsProbVec w → ParentSignal F w S γ → #S ≤ r →
      eventMass (tensor fun _ : Fin n => w)
        {z | ∃ y, (∀ k, hammingDist (y k) (F (z k) ∘ rows) ≤ e) ∧ recover y ≠ S} ≤
        #S * (1 - γ) ^ n := by
  classical
  obtain ⟨decode, ok⟩ := h
  refine ⟨fun y => univ.biUnion fun k => decode (y k), ?_⟩
  intro U _ F w S γ law signal size
  let active := fun i => {u | Pivotal (F u) i}
  let miss := fun i => {z : Fin n → U | ∀ k, z k ∈ (active i)ᶜ}
  have bound (i) (hi : i ∈ S) :
      eventMass (tensor fun _ : Fin n => w) (miss i) ≤ (1 - γ) ^ n := by
    unfold miss
    rw [eventMass_tensor_iid_all]
    refine pow_le_pow_left₀ (eventMass_nonneg law.nonneg _) ?_ _
    rw [eventMass_compl_eq law]
    apply sub_le_sub_left
    simpa [active, eventMass_def] using signal.2 i hi
  have total := (eventMass_biUnion_le
    (isProbVec_tensor fun _ : Fin n => law).nonneg S miss).trans (sum_le_sum bound)
  rw [sum_const, nsmul_eq_mul] at total
  refine le_trans ?_ total
  rw [eventMass_def, eventMass_def]
  refine sum_le_sum fun z _ => ?_
  by_cases pos : ∀ k, 0 < w (z k)
  · have nonneg := (isProbVec_tensor fun _ : Fin n => law).nonneg z
    split_ifs with fails unseen
    · exact le_rfl
    · obtain ⟨y, budget, wrong⟩ := fails
      exfalso
      apply wrong
      let P := fun k => univ.filter (fun i => Pivotal (F (z k)) i)
      have mem (k i) : i ∈ P k ↔ Pivotal (F (z k)) i := by simp [P]
      have sub (k) : P k ⊆ S := fun i hi =>
        (dependsOn_iff_pivotal _ _).mp (signal.1 _ (pos k)) i ((mem k i).mp hi)
      have correct (k) : decode (y k) = P k :=
        ok _ _ ((card_le_card (sub k)).trans size) (mem k) _ (budget k)
      ext i
      simp only [mem_biUnion, mem_univ, true_and, correct]
      refine ⟨fun ⟨k, hi⟩ => sub k hi, fun hi => ?_⟩
      by_contra missing
      apply unseen
      exact Set.mem_iUnion₂.mpr ⟨i, hi, fun k pivot => missing ⟨k, (mem k i).mpr pivot⟩⟩
    · exact nonneg
    · exact le_rfl
  · obtain ⟨k, hk⟩ := not_forall.mp pos
    have zero : tensor (fun _ : Fin n => w) z = 0 :=
      prod_eq_zero (mem_univ k) (le_antisymm (not_lt.mp hk) (law.nonneg _))
    simp [zero]

end WhichStep.Parents
