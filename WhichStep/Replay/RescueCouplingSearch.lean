module

public import WhichStep.Basic.Coupling2
public import WhichStep.Replay.RescueCouplingSearchStatement

/-! # Correctness of one-step transportation vertex enumeration

A cell alone in its row or column has mass equal to the smaller marginal. Stripping
it leaves a coupling on the remaining cells. Thus each successful sequence of removals
forces at most one table, even among couplings allowed to have extra zeros. Nonnegative
tables on either side of an open segment must vanish wherever its midpoint vanishes.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Combinatorics (CellForest)
open Basic.Probability (IsCoupling IsProbVec)
open Basic.Coupling (cellForest_of_extreme ncard_extreme_couplings_le)
open scoped Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {p q : V → ℝ} {J : V → V → ℝ}

namespace CouplingSearch

variable {S : Finset (V × V)} {c : V × V}

omit [Fintype V] in
private theorem leaf_some (h : leaf S = some c) : c ∈ S ∧
    ((∀ d ∈ S, d.1 = c.1 → d = c) ∨ ∀ d ∈ S, d.2 = c.2 → d = c) := by
  unfold leaf at h
  have htest := List.find?_some h
  exact ⟨Finset.mem_toList.mp (List.mem_of_find?_eq_some h), of_decide_eq_true htest⟩

omit [Fintype V] in
private theorem leaf_ne_none (forest : CellForest S) (ne : S.Nonempty) :
    leaf S ≠ none := by
  obtain ⟨c, hc, h⟩ := forest.exists_alone ne
  intro he
  have := List.find?_eq_none.mp he c (Finset.mem_toList.mpr hc)
  exact this (decide_eq_true h)

private theorem leaf_mass (hJ : IsCoupling p q J) (sub : ∀ x y, (x,y) ∉ S → J x y = 0)
    (h : leaf S = some c) : J c.1 c.2 = min (p c.1) (q c.2) := by
  rcases (leaf_some h).2 with row | col
  · have he : J c.1 c.2 = p c.1 := by
      rw [← hJ.row, Finset.sum_eq_single c.2]
      · intro y _ hne
        exact sub _ _ fun hy => hne (congrArg Prod.snd (row (c.1,y) hy rfl))
      · simp
    rw [← he, min_eq_left (hJ.le_right _ _)]
  · have he : J c.1 c.2 = q c.2 := by
      rw [← hJ.col, Finset.sum_eq_single c.1]
      · intro x _ hne
        exact sub _ _ fun hx => hne (congrArg Prod.fst (col (x,c.2) hx rfl))
      · simp
    rw [← he, min_eq_right (hJ.le_left _ _)]

private theorem subtract_cell (hJ : IsCoupling p q J) (sub : ∀ x y, (x,y) ∉ S → J x y = 0)
    {w : ℝ} (he : J c.1 c.2 = w) :
    IsCoupling (remove p c.1 w) (remove q c.2 w) (J - point c w) ∧
      (∀ x y, (x,y) ∉ S.erase c → (J - point c w) x y = 0) := by
  rcases c with ⟨a,b⟩
  change J a b = w at he
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    by_cases h : (x,y) = (a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [point, he]
    · simpa [point, h] using hJ.nonneg x y
  · intro x
    by_cases hx : x = a
    · subst x
      simp [point, remove, Finset.sum_sub_distrib, hJ.row]
    · simp [point, remove, hx, hJ.row]
  · intro y
    by_cases hy : y = b
    · subst y
      simp [point, remove, Finset.sum_sub_distrib, hJ.col]
    · simp [point, remove, hy, hJ.col]
  · intro x y hx
    by_cases h : (x,y) = (a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [point, he]
    · have hn : (x,y) ∉ S := fun hy => hx (Finset.mem_erase.mpr ⟨h, hy⟩)
      simp [point, h, sub _ _ hn]

/-- On a forest, or as soon as all removals succeed, every coupling on the proposed
support agrees with the reconstructed table. -/
theorem reconstruct (hJ : IsCoupling p q J) (sub : ∀ x y, (x,y) ∉ S → J x y = 0)
    (ok : CellForest S ∨ peel #S S p q ≠ none) : peel #S S p q = some J := by
  induction hn : #S generalizing S p q J with
  | zero =>
    have hz : J = 0 := funext fun x => funext fun y =>
      sub x y (by simp [Finset.card_eq_zero.mp hn])
    simp [peel, hz]
  | succ n ih =>
    rw [hn] at ok
    cases h : leaf S with
    | none =>
      rcases ok with forest | some
      · exact (leaf_ne_none forest (Finset.card_pos.mp (by omega)) h).elim
      · exact (some (by rw [peel, h])).elim
    | some c =>
      let w := min (p c.1) (q c.2)
      have he : J c.1 c.2 = w := leaf_mass hJ sub h
      obtain ⟨hK, subK⟩ := subtract_cell hJ sub he
      have hcard : #(S.erase c) = n := by
        rw [Finset.card_erase_of_mem (leaf_some h).1, hn, Nat.add_sub_cancel]
      have ok' : CellForest (S.erase c) ∨
          peel #(S.erase c) (S.erase c) (remove p c.1 w) (remove q c.2 w) ≠ none := by
        rcases ok with forest | some
        · exact .inl (forest.mono (Finset.erase_subset c S))
        · right
          rw [hcard]
          intro hf
          apply some
          simp [peel, h, ← show w = min (p c.1) (q c.2) from rfl, hf]
      have hre := ih hK subK ok' hcard
      rw [peel, h]
      change (peel n (S.erase c) (remove p c.1 w) (remove q c.2 w)).map
        (fun L => L + point c w) = some J
      rw [hre, Option.map_some, sub_add_cancel]

private theorem mem_candidate :
    J ∈ candidate p q S ↔ peel #S S p q = some J ∧ IsCoupling p q J ∧
      ∀ x y, (x,y) ∉ S → J x y = 0 := by
  unfold candidate
  cases peel #S S p q with
  | none => simp
  | some L =>
    simp only [Option.some.injEq]
    by_cases he : L = J
    · subst L
      split_ifs with h
      · exact ⟨fun _ => ⟨rfl, ⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun _ => by simp⟩
      · exact ⟨fun hempty => (Finset.notMem_empty _ hempty).elim, fun hJ =>
          (h ⟨hJ.2.1.nonneg, hJ.2.1.row, hJ.2.1.col, hJ.2.2⟩).elim⟩
    · split_ifs <;> simp [he, Ne.symm he]

omit [DecidableEq V] in
theorem supports_card (p q : V → ℝ) :
    #(supports p q) = 2 ^ (#{x | 0 < p x} * #{y | 0 < q y}) := by
  simp [supports]

end CouplingSearch

open CouplingSearch

/-- The support search and leaf removal return exactly the extreme couplings. -/
theorem mem_couplingSearch (hp : IsProbVec p) (_hq : IsProbVec q) :
    J ∈ couplingSearch p q ↔ J ∈ {L | IsCoupling p q L}.extremePoints ℝ := by
  rw [couplingSearch, Finset.mem_biUnion]
  constructor
  · rintro ⟨S, _, hS⟩
    obtain ⟨hs, hJ, sub⟩ := mem_candidate.mp hS
    refine ⟨hJ, ?_⟩
    rintro L (hL : IsCoupling p q L) M (hM : IsCoupling p q M) ⟨a, b, ha, hb, _, h⟩
    have subL (x y : V) (hn : (x,y) ∉ S) : L x y = 0 := by
      have he := congrFun (congrFun h x) y
      change a * L x y + b * M x y = J x y at he
      rw [sub x y hn] at he
      by_contra hne
      have hpos := mul_pos ha (lt_of_le_of_ne (hL.nonneg x y) (Ne.symm hne))
      exact (add_pos_of_pos_of_nonneg hpos (mul_nonneg hb.le (hM.nonneg x y))).ne' he
    exact Option.some.inj ((reconstruct hL subL (.inr (by simp [hs]))).symm.trans hs)
  · intro h
    have hJ : IsCoupling p q J := h.1
    let S := Finset.univ.filter fun c : V × V => J c.1 c.2 ≠ 0
    have sub (x y : V) : (x,y) ∉ S → J x y = 0 := by simp [S]
    refine ⟨S, Finset.mem_powerset.mpr ?_,
      mem_candidate.mpr ⟨reconstruct hJ sub (.inl (cellForest_of_extreme hp.sum_eq_one h)),
        hJ, sub⟩⟩
    intro c hc
    have hpos := lt_of_le_of_ne (hJ.nonneg c.1 c.2) (Finset.mem_filter.mp hc).2.symm
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.trans_le (hJ.le_left _ _)⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.trans_le (hJ.le_right _ _)⟩⟩

/-- **Correctness and size of the deterministic one-step vertex search.** -/
theorem couplingSearchCorrect : CouplingSearchCorrect.{u} := by
  intro V _ _ p q hp hq
  refine ⟨fun _ => mem_couplingSearch hp hq, fun n rows cols => ⟨?_, ?_⟩⟩
  · rw [supports_card]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul rows cols)
  · have eq : (couplingSearch p q : Set (V → V → ℝ)) =
        {L | IsCoupling p q L}.extremePoints ℝ := Set.ext fun _ => mem_couplingSearch hp hq
    rw [← Set.ncard_coe_finset, eq]
    exact (ncard_extreme_couplings_le hp hq rows cols).2

end WhichStep.Replay
