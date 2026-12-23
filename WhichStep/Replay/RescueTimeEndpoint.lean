module

public import WhichStep.Replay.RescueFewTokensSearch
public import WhichStep.Replay.RescueTimeCertificate
public import WhichStep.Replay.RescueTimeEndpointStatement
public import WhichStep.Replay.RescueTimeLinear

/-! # The exact rescue interval from bounded witnesses -/

@[expose] public section

namespace WhichStep.Replay.RescueTime

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Feasibility (LinearProgram)
open Basic.Compatibility (pairCostProgramSize tablePolytope_nonempty)
open scoped Finset

private theorem witness_below {J E : Type*} [Fintype J] [Fintype E] [DecidableEq J]
    {L : LinearProgram J E Empty ℝ} {D C : ℕ} {s t : ℝ} (scale : CommonScale L D C)
    (sign : s = 1 ∨ s = -1) (ne : L.values.Nonempty)
    (bound : ∀ z ∈ L.values, s * z ≤ s * t) :
    ∃ z, EndpointWitness L C s z ∧ s * z ≤ s * t := by
  rcases sign with rfl|rfl
  · have hi : BddAbove L.values := ⟨t,fun z hz => by simpa using bound z hz⟩
    have opt := scale.isClosed.isGreatest_csSup ne hi
    exact ⟨_,(endpoints_iff scale _).2.mp opt,bound _ opt.1⟩
  · have lo : BddBelow L.values := ⟨t,fun z hz => by simpa using bound z hz⟩
    have opt := scale.isClosed.isLeast_csInf ne lo
    exact ⟨_,(endpoints_iff scale _).1.mp opt,bound _ opt.1⟩

private theorem searchWitness_iff {V : Type*} [Fintype V] [DecidableEq V]
    {K : TokenKernel V} {h h' : List V} {G : TwoStepLaws V → HistoryGroups V}
    {w : List V → List V → ℝ} {s t : ℝ} {C D : ℕ} (hK : IsRowStochastic K)
    (fit : ∀ P ∈ twoStepSearch K h h', (G P).Fits P)
    (scales : ∀ P ∈ twoStepSearch K h h',
      CommonScale (thirdStepProgram K w h h' P (G P)) D C)
    (sign : s = 1 ∨ s = -1)
    (mem : t ∈ ⋃ P ∈ twoStepSearch K h h', (thirdStepProgram K w h h' P (G P)).values)
    (opt : ∀ z ∈ ⋃ P ∈ twoStepSearch K h h', (thirdStepProgram K w h h' P (G P)).values,
      s * z ≤ s * t) (v : ℝ) :
    SearchWitness K h h' G w C s v ↔ v = t := by
  simp only [Set.mem_iUnion] at mem opt
  obtain ⟨P,hP,hit⟩ := mem
  have bound (R) (hr : R ∈ twoStepSearch K h h') (z)
      (hz : z ∈ (thirdStepProgram K w h h' R (G R)).values) : s * z ≤ s * t :=
    opt z ⟨R,hr,hz⟩
  constructor
  · rintro ⟨⟨R,hr,cert⟩,all⟩
    obtain ⟨z,hz,le⟩ := all P hP
    have sn : s ≠ 0 := by rcases sign with rfl|rfl <;> norm_num
    exact mul_left_cancel₀ sn (le_antisymm (bound R hr v cert.bounds.1)
      ((hz.bounds.2 t hit).trans le))
  · rintro rfl
    refine ⟨⟨P,hP,signedOptimum _ (scales P hP) sign hit (bound P hP)⟩,fun R hr => ?_⟩
    obtain ⟨μ,hm⟩ := tablePolytope_nonempty (fun i => K (twoMore h h' i))
      (fun i => hK _)
    exact witness_below (scales R hr) sign
      ⟨_,(mem_thirdStepProgram_values_iff hK (fit R hr)).mpr ⟨μ,hm,rfl⟩⟩ (bound R hr)

/-- Concrete upper bounds on dimensions and scaled entry sizes give a
uniform length bound for any certified objective value. -/
theorem ratio_of_dimensions {J E : Type*} [Fintype J] [Fintype E] [DecidableEq J]
    {P : LinearProgram J E Empty ℝ} {D C N B : ℕ} {s t : ℝ}
    (cert : EndpointWitness P C s t) (scale : CommonScale P D C)
    (dims : 2 * Fintype.card E + 2 * Fintype.card J + 2 ≤ N) (c : C.size ≤ B) :
    ShortRatio ((N.size + B) * N + 1) t := by
  let m := Fintype.card (E ⊕ E ⊕ Empty ⊕ J) + Fintype.card J + 1 + 1
  have small : m ≤ N := by
    simp only [m,Fintype.card_sum,Fintype.card_empty]
    omega
  obtain ⟨a,b,pos,e,na,nb⟩ := cert.ratio scale
  have le := Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add (Nat.size_le_size small) c)
    small) 1
  exact ⟨a,b,pos,e,na.trans le,nb.trans le⟩

private theorem ratio_of_search {n : ℕ} {K : TokenKernel (Fin n)} {h h' : List (Fin n)}
    {G : TwoStepLaws (Fin n) → HistoryGroups (Fin n)} {w : List (Fin n) → List (Fin n) → ℝ}
    {s t : ℝ} {D j W R L : ℕ} (hK : IsRowStochastic K) (small : D.size ≤ L)
    (groups : ∀ P ∈ twoStepSearch K h h', (G P).count ≤ R ∧
      ∀ i < (G P).count, #((G P).group i) ≤ W)
    (scales : ∀ P ∈ twoStepSearch K h h',
      CommonScale (thirdStepProgram K w h h' P (G P)) (D * D ^ (j + 2))
        ((W ^ 2 + 1) * (D * D ^ (j + 2))))
    (cert : SearchWitness K h h' G w ((W ^ 2 + 1) * (D * D ^ (j + 2))) s t) :
    let N := 2 * (R * (1 + W * n + n ^ W)) + 2 * (R * n ^ W) + 2
    ShortRatio ((N.size + ((W ^ 2 + 1).size + L * (j + 3))) * N + 1) t := by
  have : Nonempty (Fin n) := (hK h).nonempty
  obtain ⟨P,hp,witness⟩ := cert.1
  obtain ⟨count,width⟩ := groups P hp
  obtain ⟨vars,eqs,_⟩ := pairCostProgramSize (V := Fin n) (G P).group _ W width
  rw [Fintype.card_fin] at vars eqs
  apply ratio_of_dimensions witness (scales P hp)
  · exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left _ (eqs.trans (Nat.mul_le_mul_right _ count)))
      (Nat.mul_le_mul_left _ (vars.trans (Nat.mul_le_mul_right _ count)))) 2
  · rw [Nat.size_le,pow_add (2 : ℕ),pow_mul (2 : ℕ),← pow_succ' D]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.pow_lt_pow_left (Nat.size_le.mp small)
      (by omega))

/-- The finite search certifies exactly the two ends of the entire
interval. Every listed LP participates in the comparison. -/
theorem rescueSearchCertificates : RescueSearchCertificates := by
  intro n k K hK g f h h' len ne j order n₁ n₂ l₁ r₁ l₂ r₂ G Q L R W N bits
  have binary (a) : f a = 0 ∨ f a = 1 := by cases e : g a <;> simp [f,e]
  obtain ⟨low,high,le,range,left,right⟩ :=
    rescueFewTokensEndpoints hK binary len ne order l₁ r₁ l₂ r₂
  obtain ⟨eq,_,_,groups⟩ := rescueFewTokensSearch hK l₁ r₁ l₂ r₂
  obtain ⟨D,pos,small,data⟩ := thirdStepProgramBits (k := k) hK g j h h'
  have fit (P) (hp : P ∈ twoStepSearch K h h') : (G P).Fits P := (groups P hp).1
  have scales (P) (hp : P ∈ twoStepSearch K h h') :=
    data P (by rwa [← eq,Finset.mem_coe]) (G P) (n₂ + 1) (groups P hp).2.2
  have lower := searchWitness_iff hK fit (fun P hp => (scales P hp).1.commonScale pos)
    (s := -1) (.inr rfl) left.1 (fun z hz => by simpa using left.2 hz)
  have upper := searchWitness_iff hK fit (fun P hp => (scales P hp).2.commonScale pos)
    (s := 1) (.inl rfl) right.1 (fun z hz => by simpa using right.2 hz)
  refine ⟨D,low,high,pos,small,le,range,?_,?_,lower,upper⟩
  · exact ratio_of_search (R := R) (W := W) (j := j) hK small (fun P hp => (groups P hp).2)
      (fun P hp => (scales P hp).1.commonScale pos) ((lower low).mpr rfl)
  · exact ratio_of_search (R := R) (W := W) (j := j) hK small (fun P hp => (groups P hp).2)
      (fun P hp => (scales P hp).2.commonScale pos) ((upper high).mpr rfl)

end WhichStep.Replay.RescueTime
