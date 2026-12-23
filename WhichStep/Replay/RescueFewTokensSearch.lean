module

public import WhichStep.Replay.RescueCouplingSearch
public import WhichStep.Replay.RescueFewTokens
public import WhichStep.Replay.RescueFewTokensSearchStatement

/-! # Finding a bounded grouping for each pair of extreme laws -/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (bagSeparator precedingBags)
open scoped Finset

universe u

namespace HistoryGroups

variable {V : Type u} [DecidableEq V] {R W : ℕ}

omit [DecidableEq V] in
/-- Number of candidates in the grouping search, polynomial in the vocabulary
size for fixed R and W. -/
theorem card_code [Fintype V] (R W : ℕ) : Fintype.card (ThirdStepCode V R W) =
    (R + 1) * ((R + 1) * (2 * Fintype.card V ^ 2 + 1) ^ W) ^ R := by
  simp only [ThirdStepCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_sum, Fintype.card_fin]
  rw [sq, two_mul]

private theorem list_group {I : Type*} [DecidableEq I] (S : Finset I) (h : S.card ≤ W) :
    ∃ f : Fin W → Option I, (Finset.univ.image f).eraseNone = S := by
  let e := Fintype.equivFin S
  have size : Fintype.card S ≤ W := by simpa using h
  let f (i : Fin W) : Option I :=
    if hi : i.val < Fintype.card S then some (e.symm ⟨i.val,hi⟩).val else none
  refine ⟨f, ?_⟩
  ext a
  rw [Finset.mem_eraseNone,Finset.mem_image]
  constructor
  · rintro ⟨i, _, he⟩
    unfold f at he
    split at he
    · rw [← Option.some.inj he]
      exact Subtype.property _
    · contradiction
  · intro ha
    let b : S := ⟨a,ha⟩
    refine ⟨⟨(e b).val,(e b).isLt.trans_le size⟩,Finset.mem_univ _,?_⟩
    simp [f,b]
    simpa using (e b).isLt

private theorem exists_code {G : HistoryGroups V} {P : TwoStepLaws V}
    (fit : G.Fits P) (small : G.count ≤ R) (width : ∀ k < G.count, #(G.group k) ≤ W) :
    ∃ c : ThirdStepCode V R W, (decode c).Fits P := by
  choose rows hrows using fun k hk => list_group (G.group k) (width k hk)
  let c : ThirdStepCode V R W := (⟨G.count, Nat.lt_succ_of_le small⟩,fun k =>
    (⟨min (G.parent k) R, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      if hk : k.val < G.count then rows k hk else fun _ => none))
  have group (k : ℕ) (hk : k < G.count) : (decode c).group k = G.group k := by
    simp [decode,c,hk.trans_le small,hk,hrows]
  refine ⟨c,⟨?_,?_⟩⟩
  · intro k hk pos
    change k < G.count at hk
    obtain ⟨parent,sub⟩ := fit.running k hk pos
    have par : (decode c).parent k = G.parent k := by
      simp [decode,c,hk.trans_le small,min_eq_left ((parent.trans hk).le.trans small)]
    have prev : precedingBags (decode c).group k = precedingBags G.group k := by
      apply Finset.biUnion_congr rfl
      exact fun l hl => group l ((Finset.mem_range.mp hl).trans hk)
    rw [par,bagSeparator,prev,group k hk,group _ (parent.trans hk)]
    exact ⟨parent,sub⟩
  · intro b b' a a' h h'
    obtain ⟨k,hk,left,right⟩ := fit.covered b b' a a' h h'
    refine ⟨k,hk,?_⟩
    rw [group k hk]
    exact ⟨left,right⟩

variable [Fintype V]

theorem checkFit_iff (P : TwoStepLaws V) (G : HistoryGroups V) :
    checkFit P G = true ↔ G.Fits P := by
  simp only [checkFit,Bool.and_eq_true,decide_eq_true_eq,Finset.mem_range]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.running,h.covered⟩⟩

/-- The grouping search succeeds whenever a grouping of the specified size fits. -/
theorem search_fits {G : HistoryGroups V} {P : TwoStepLaws V}
    (fit : G.Fits P) (small : G.count ≤ R) (width : ∀ k < G.count, #(G.group k) ≤ W) :
    (search R W P).Fits P ∧ (search R W P).count ≤ R ∧
      ∀ k < (search R W P).count, #((search R W P).group k) ≤ W := by
  obtain ⟨c,hc⟩ := exists_code fit small width
  let codes := (Finset.univ : Finset (ThirdStepCode V R W)).filter fun c => checkFit P (decode c)
  have mem : c ∈ codes.toList := by simp [codes, checkFit_iff,hc]
  obtain ⟨a,rest,eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem mem)
  have ha : a ∈ codes := Finset.mem_toList.mp (by rw [eq]; simp)
  have same : search R W P = decode a := by
    change decode (codes.toList.headD _) = decode a
    rw [eq]
    rfl
  rw [same]
  refine ⟨(checkFit_iff _ _).mp (Finset.mem_filter.mp ha).2,
    Nat.le_of_lt_succ a.1.isLt,fun k hk => ?_⟩
  have lt := hk.trans_le (Nat.le_of_lt_succ a.1.isLt)
  rw [show (decode a).group k = _ from dite_eq_left lt]
  exact (Finset.card_eraseNone_le _).trans (Finset.card_image_le.trans (by simp))

end HistoryGroups

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {h h' : List V}

/-- The first-step list and the conditional second-step lists produce precisely
the choices required by the two-support optimization. -/
theorem twoStepSearch_eq (hK : IsRowStochastic K) (h h' : List V) :
    (twoStepSearch K h h' : Set (TwoStepLaws V)) = extremeLaws K h h' := by
  ext ⟨J,L⟩
  rw [Finset.mem_coe,twoStepSearch,Finset.mem_biUnion]
  constructor
  · rintro ⟨J,hJ,h⟩
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp h
    cases eq
    refine ⟨(mem_couplingSearch (hK _) (hK _)).mp hJ,fun b b' => ?_⟩
    have mem := Fintype.mem_piFinset.mp hf (b,b')
    constructor
    · intro zero
      change J b b' = 0 at zero
      simpa [zero] using mem
    · intro ne
      change J b b' ≠ 0 at ne
      apply (mem_couplingSearch (hK _) (hK _)).mp
      simpa [ne] using mem
  · rintro ⟨first,second⟩
    refine ⟨J,(mem_couplingSearch (hK _) (hK _)).mpr first,Finset.mem_image.mpr
      ⟨fun c => L c.1 c.2,Fintype.mem_piFinset.mpr fun c => ?_,rfl⟩⟩
    by_cases zero : J c.1 c.2 = 0
    · simpa [zero] using (second c.1 c.2).1 zero
    · simpa [zero] using (mem_couplingSearch (hK _) (hK _)).mpr ((second c.1 c.2).2 zero)

/-- Finite enumeration of all first and second choices and a bounded search
for one fitting family of groups per choice. -/
theorem rescueFewTokensSearch : RescueFewTokensSearch.{u} := by
  intro V _ _ K hK h h' n₁ n₂ l₁ r₁ l₂ r₂
  refine ⟨twoStepSearch_eq hK h h',?_,HistoryGroups.card_code _ _,fun P hP => ?_⟩
  · rw [← Set.ncard_coe_finset,twoStepSearch_eq hK]
    exact (ncard_extremeLaws_le hK l₁ r₁ l₂ r₂).2
  · have mem : P ∈ extremeLaws K h h' := by
      rwa [← twoStepSearch_eq hK,Finset.mem_coe]
    obtain ⟨G,fit,small,width,_⟩ := exists_groups_fit hK l₁ r₁ l₂ r₂ mem
    exact HistoryGroups.search_fits fit small width

/-- The two endpoint programs can use the enumerated choices and the first
passing grouping, with no selection of an unknown family of programs. -/
theorem rescueFewTokensEndpoints (hK : IsRowStochastic K)
    {g : List V → ℝ} (hg : ∀ s, g s = 0 ∨ g s = 1)
    (len : h.length = h'.length) (ne : h ≠ h') {j : ℕ} (order : j ≤ 2 ∨
      OrderedChances K g (h.length + (3 + j)) {s | Reaches K h s} (h.length + 4) ∧
        OrderedChances K g (h.length + (3 + j)) {s | Reaches K h' s} (h.length + 4))
    {n₁ n₂ : ℕ} (l₁ : #{b | 0 < K h b} ≤ n₁) (r₁ : #{b | 0 < K h' b} ≤ n₁)
    (l₂ : ∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂)
    (r₂ : ∀ b, 0 < K h' b → #{a | 0 < K (h' ++ [b]) a} ≤ n₂) :
    let G := HistoryGroups.search ((2 * n₁ - 1) * n₂) (n₂ + 1) (V := V)
    let Q := fun s => ({K s} : Set _)
    ∃ low high, low ≤ high ∧ pairValues K (rescues g) (3 + j) h h' = Set.Icc low high ∧
      IsLeast (⋃ P ∈ twoStepSearch K h h',
        (thirdStepProgram K (pairLow Q Q (rescues g) j) h h' P (G P)).values) low ∧
      IsGreatest (⋃ P ∈ twoStepSearch K h h',
        (thirdStepProgram K (pairHigh Q Q (rescues g) j) h h' P (G P)).values) high := by
  obtain ⟨eq,_,_,good⟩ := rescueFewTokensSearch hK l₁ r₁ l₂ r₂
  obtain ⟨_,_,low,high,le,range,ends⟩ := rescueFewTokens hK hg len ne order l₁ r₁ l₂ r₂
  let G := HistoryGroups.search ((2 * n₁ - 1) * n₂) (n₂ + 1) (V := V)
  have hits (P) (hP : P ∈ extremeLaws K h h') : (G P).Fits P :=
    (good P (by rwa [← Finset.mem_coe,eq])).1
  refine ⟨low,high,le,range,?_⟩
  have mem (P) : P ∈ twoStepSearch K h h' ↔ P ∈ extremeLaws K h h' := by
    rw [← eq,Finset.mem_coe]
  simpa only [mem] using ends G hits

end WhichStep.Replay
