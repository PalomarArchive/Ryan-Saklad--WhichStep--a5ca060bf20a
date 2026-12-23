module

public import WhichStep.Parents.ParentCostStatement

/-! # Reading a list of arrays and explaining every difference

The search reads all rows of a list of arrays, each array on its own unit. Then it goes once
through all pairs of rows on the same unit. A pair is *open* if its rows agree on the known inputs
and have different answers (`OpenPair`). Then some unknown input is responsible, and the search
carries out a given step on the pair, for instance a bisection. The pass stops at `r` parents.

`closePairs_spec` lists what the pass guarantees if every step finds an input on which the two rows
differ and pays for each new parent once. The whole pass then also pays for each new parent once.
At the end no pair is open or `r` parents are known. The parents that the step finds on the first
open pair are among the parents known at the end.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Sequence

/-! ### Closing the open pairs -/

section Close

variable {J I Y : Type*}

/-- Two settings that are read on the same unit. -/
abbrev RowPair (J I : Type*) := J × (I → Bool) × (I → Bool)

/-- A pair of rows is open for the known set `R` if the rows agree on `R` and have different
answers. Then an unknown input is responsible for the difference. -/
def OpenPair (answers : UnitQuery J I → Y) (R : Finset I) (p : RowPair J I) : Prop :=
  (∀ i ∈ R, p.2.1 i = p.2.2 i) ∧ answers (p.1, p.2.1) ≠ answers (p.1, p.2.2)

/-- Openness only depends on the answers to the two rows. -/
theorem openPair_congr {f g : UnitQuery J I → Y} {p : RowPair J I}
    (first : f (p.1, p.2.1) = g (p.1, p.2.1)) (second : f (p.1, p.2.2) = g (p.1, p.2.2))
    (R : Finset I) : OpenPair f R p ↔ OpenPair g R p := by
  rw [OpenPair, OpenPair, first, second]

/-- A closed pair stays closed when more inputs become known. -/
theorem OpenPair.anti {answers : UnitQuery J I → Y} {R R' : Finset I} {p : RowPair J I}
    (h : OpenPair answers R' p) (sub : R ⊆ R') : OpenPair answers R p :=
  ⟨fun i hi => h.1 i (sub hi), h.2⟩

variable (r : ℕ) (step : RowPair J I → Finset I → QueryTree (UnitQuery J I) Y (Finset I))
  (known : UnitQuery J I → Y)

open Classical in
/-- Go once through a list of pairs. If a pair is open for the current known set, carry out `step`
on it. The function `known` holds the answers that were read before. Stop at `r` parents. -/
noncomputable def closePairs :
    List (RowPair J I) → Finset I → QueryTree (UnitQuery J I) Y (Finset I)
  | [], R => .done R
  | p :: ps, R =>
    if #R < r ∧ OpenPair known R p then (step p R).bind (closePairs ps) else closePairs ps R

variable {r step known}

/-- What a step has to do on an open pair: keep the known set, find an input on which the two rows
differ, stop at `r` parents, and read at most `c` settings for each new parent. -/
def StepSound (answers : UnitQuery J I → Y) (r c : ℕ)
    (step : RowPair J I → Finset I → QueryTree (UnitQuery J I) Y (Finset I)) (p : RowPair J I) :
    Prop :=
  ∀ R, #R < r → OpenPair answers R p →
    R ⊆ (step p R).run answers ∧ (∃ i ∈ (step p R).run answers, p.2.1 i ≠ p.2.2 i) ∧
    #((step p R).run answers) ≤ r ∧
    (step p R).depth answers ≤ c * (#((step p R).run answers) - #R)

/-- **One pass closes every pair.** Each new parent is paid once. At the end either `r` parents are
known or no pair of the list is open. If some pair was open at the start, then the parents that
the step finds on the first such pair are known at the end. -/
theorem closePairs_spec {answers : UnitQuery J I → Y} {c : ℕ} {ps : List (RowPair J I)}
    (same : ∀ p ∈ ps, known (p.1, p.2.1) = answers (p.1, p.2.1) ∧
      known (p.1, p.2.2) = answers (p.1, p.2.2))
    (sound : ∀ p ∈ ps, StepSound answers r c step p) {R : Finset I} (hR : #R ≤ r) :
    R ⊆ (closePairs r step known ps R).run answers ∧
    #((closePairs r step known ps R).run answers) ≤ r ∧
    (closePairs r step known ps R).depth answers ≤
      c * (#((closePairs r step known ps R).run answers) - #R) ∧
    (#((closePairs r step known ps R).run answers) < r →
      ∀ p ∈ ps, ¬ OpenPair answers ((closePairs r step known ps R).run answers) p) ∧
    (#R < r → (∃ p ∈ ps, OpenPair answers R p) → ∃ p ∈ ps, OpenPair answers R p ∧
      (step p R).run answers ⊆ (closePairs r step known ps R).run answers) := by
  induction ps generalizing R with
  | nil => exact ⟨subset_rfl, hR, Nat.zero_le _, by simp, by simp⟩
  | cons p ps ih =>
    have same' : ∀ p ∈ ps, known (p.1, p.2.1) = answers (p.1, p.2.1) ∧
      known (p.1, p.2.2) = answers (p.1, p.2.2) := fun q hq => same q (List.mem_cons_of_mem _ hq)
    have sound' : ∀ p ∈ ps, StepSound answers r c step p :=
      fun q hq => sound q (List.mem_cons_of_mem _ hq)
    have here := same p List.mem_cons_self
    have eq : OpenPair known R p ↔ OpenPair answers R p := openPair_congr here.1 here.2 R
    by_cases go : #R < r ∧ OpenPair known R p
    · obtain ⟨grow, ⟨i, hi, differ⟩, card, cost⟩ := sound p List.mem_cons_self R go.1 (eq.mp go.2)
      obtain ⟨grow', card', cost', closed, first⟩ := ih same' sound' card
      have tree : closePairs r step known (p :: ps) R =
          (step p R).bind (closePairs r step known ps) := by
        rw [closePairs, ite_eq_left go]
      rw [tree, QueryTree.run_bind, QueryTree.depth_bind]
      refine ⟨grow.trans grow', card', ?_, fun small q hq => ?_, fun _ _ => ?_⟩
      · have l := card_le_card grow
        have l' := card_le_card grow'
        refine (Nat.add_le_add cost cost').trans (le_of_eq ?_)
        rw [← Nat.mul_add]
        congr 1
        omega
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact fun h => differ (h.1 i (grow' hi))
        · exact closed small q hq
      · exact ⟨p, List.mem_cons_self, eq.mp go.2, grow'⟩
    · obtain ⟨grow', card', cost', closed, first⟩ := ih same' sound' hR
      have tree : closePairs r step known (p :: ps) R = closePairs r step known ps R := by
        rw [closePairs, ite_eq_right go]
      rw [tree]
      refine ⟨grow', card', cost', fun small q hq => ?_, fun lt => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact fun h => go ⟨(card_le_card grow').trans_lt small, eq.mpr (h.anti grow')⟩
        · exact closed small q hq
      · rintro ⟨q, hq, hopen⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd ⟨lt, eq.mpr hopen⟩ go
        · obtain ⟨q', hq', open', sub⟩ := first lt ⟨q, hq, hopen⟩
          exact ⟨q', List.mem_cons_of_mem _ hq', open', sub⟩

/-- A property of the known set that every step keeps is kept by the whole pass. -/
theorem closePairs_keeps {answers : UnitQuery J I → Y} {Good : Finset I → Prop}
    {ps : List (RowPair J I)}
    (same : ∀ p ∈ ps, known (p.1, p.2.1) = answers (p.1, p.2.1) ∧
      known (p.1, p.2.2) = answers (p.1, p.2.2))
    (keep : ∀ p ∈ ps, ∀ R, Good R → OpenPair answers R p → Good ((step p R).run answers))
    {R : Finset I} (hR : Good R) : Good ((closePairs r step known ps R).run answers) := by
  induction ps generalizing R with
  | nil => exact hR
  | cons p ps ih =>
    have here := same p List.mem_cons_self
    have next {R : Finset I} (hR : Good R) := ih (fun q hq => same q (List.mem_cons_of_mem _ hq))
      (fun q hq => keep q (List.mem_cons_of_mem _ hq)) hR
    rw [closePairs]
    split_ifs with go
    · rw [QueryTree.run_bind]
      exact next (keep p List.mem_cons_self R hR ((openPair_congr here.1 here.2 R).mp go.2))
    · exact next hR

end Close

/-! ### Reading a list of arrays -/

section Read

variable {J I Y : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- All rows of a list of arrays, each on the unit of its array. -/
noncomputable def allRows (M : J → Finset (I → Bool)) : List (UnitQuery J I) :=
  (univ.filter fun q : UnitQuery J I => q.2 ∈ M q.1).toList

/-- All pairs of rows on the same unit. -/
noncomputable def allPairs (M : J → Finset (I → Bool)) : List (RowPair J I) :=
  (univ.filter fun p : RowPair J I => p.2.1 ∈ M p.1 ∧ p.2.2 ∈ M p.1).toList

omit [DecidableEq J] in
theorem mem_allRows {M : J → Finset (I → Bool)} {q : UnitQuery J I} :
    q ∈ allRows M ↔ q.2 ∈ M q.1 := by
  simp [allRows]

omit [DecidableEq J] in
theorem mem_allPairs {M : J → Finset (I → Bool)} {p : RowPair J I} :
    p ∈ allPairs M ↔ p.2.1 ∈ M p.1 ∧ p.2.2 ∈ M p.1 := by
  simp [allPairs]

omit [DecidableEq J] in
theorem length_allRows (M : J → Finset (I → Bool)) : (allRows M).length = ∑ j, #(M j) := by
  rw [allRows, length_toList, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter]
  congr 1
  ext x
  simp

variable [Nonempty Y]

/-- Read all rows of a list of arrays. Then go through all pairs of rows on the same unit and carry
out `step answers` on each pair that is still open. -/
noncomputable def readArrays (r : ℕ)
    (step : (UnitQuery J I → Y) → RowPair J I → Finset I →
      QueryTree (UnitQuery J I) Y (Finset I))
    (M : J → Finset (I → Bool)) (R : Finset I) : QueryTree (UnitQuery J I) Y (Finset I) :=
  (QueryTree.askAll (allRows M) fun _ => Classical.arbitrary Y).bind fun known =>
    closePairs r (step known) known (allPairs M) R

/-- What the search has stored after it has read the rows of `M`: the answers of the units on these
rows and an arbitrary value everywhere else. -/
noncomputable def stored (answers : UnitQuery J I → Y) (M : J → Finset (I → Bool)) :
    UnitQuery J I → Y :=
  fun q => if q ∈ allRows M then answers q else Classical.arbitrary Y

theorem stored_of_mem (answers : UnitQuery J I → Y) {M : J → Finset (I → Bool)} {j : J}
    {x : I → Bool} (hx : x ∈ M j) : stored answers M (j, x) = answers (j, x) :=
  ite_eq_left (mem_allRows.mpr hx)

theorem stored_of_pair (answers : UnitQuery J I → Y) {M : J → Finset (I → Bool)}
    {p : RowPair J I} (hp : p ∈ allPairs M) :
    stored answers M (p.1, p.2.1) = answers (p.1, p.2.1) ∧
      stored answers M (p.1, p.2.2) = answers (p.1, p.2.2) :=
  ⟨stored_of_mem answers (mem_allPairs.mp hp).1, stored_of_mem answers (mem_allPairs.mp hp).2⟩

theorem run_readArrays (r : ℕ)
    (step : (UnitQuery J I → Y) → RowPair J I → Finset I →
      QueryTree (UnitQuery J I) Y (Finset I))
    (M : J → Finset (I → Bool)) (R : Finset I) (answers : UnitQuery J I → Y) :
    (readArrays r step M R).run answers =
      (closePairs r (step (stored answers M)) (stored answers M) (allPairs M) R).run answers := by
  rw [readArrays, QueryTree.run_bind, QueryTree.run_askAll]
  rfl

theorem depth_readArrays (r : ℕ)
    (step : (UnitQuery J I → Y) → RowPair J I → Finset I →
      QueryTree (UnitQuery J I) Y (Finset I))
    (M : J → Finset (I → Bool)) (R : Finset I) (answers : UnitQuery J I → Y) :
    (readArrays r step M R).depth answers = ∑ j, #(M j) +
      (closePairs r (step (stored answers M)) (stored answers M) (allPairs M) R).depth answers := by
  rw [readArrays, QueryTree.depth_bind, QueryTree.run_askAll, QueryTree.depth_askAll,
    length_allRows]
  rfl

end Read

end WhichStep.Parents
