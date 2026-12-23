module

public import WhichStep.Replay.FewTime
public import WhichStep.Replay.FewTimeCertificatesStatement
public import WhichStep.Replay.FewTimeScale
public import WhichStep.Replay.RescueTimeCertificate

/-! # Checking the whole answer by integer optimality witnesses -/

@[expose] public section

namespace WhichStep.Replay.FewTime

open Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (tablePolytope_nonempty)
open RescueTime (endpoints_iff boundedEndpoints)

private theorem solvable {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V}
    (hK : IsRowStochastic K) {h h' : List V} {P : TwoStepLaws V}
    (choice : P ∈ extremeLaws K h h') (c : List V → List V → ℝ) (j : ℕ) :
    (((initial K h h' P).unroll K j).program c).IsSolvable := by
  let v := pairLow (fun h => {K h}) (fun h => {K h}) c j
  obtain ⟨μ, hμ⟩ := tablePolytope_nonempty (fun i => K (twoMore h h' i)) (fun i => hK _)
  have mem : choiceMean v h h' P μ ∈ ((initial K h h' P).program v).values := by
    rw [initial_eq]
    exact (mem_thirdStepProgram_values_iff hK (fits choice)).mpr ⟨μ, hμ, rfl⟩
  obtain ⟨x, hx, _⟩ := ((initial K h h' P).lower hK c (initial_nonneg choice) j).1 mem
  exact ⟨x,hx⟩

theorem flowCertificates : FlowCertificates := by
  classical
  intro n k K hK g G h h' len ne j order S F
  have binary (u : List (Fin n)) : G u = 0 ∨ G u = 1 := by
    cases e : g u <;> simp [G, e]
  obtain ⟨l, u, range, lo, hi⟩ := exactFlow hK binary len ne order
  obtain ⟨D, pos, bits, scale⟩ := explicit_scale hK g j h h'
  let R := fun P => ((F P).program (rescues G)).values
  have extreme (P) (hp : P ∈ S) : P ∈ extremeLaws K h h' := by
    rw [← twoStepSearch_eq hK]
    exact hp
  refine ⟨D, pos, bits, fun P hp => scale P (extreme P hp), ?_⟩
  have sub (P) (hp : P ∈ S) : R P ⊆ costs K h h' (rescues G) j :=
    fun _ ht => mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hp, ht⟩⟩
  have fromData (P) (hp : P ∈ S) (a b : ℝ) :
      Attested (F P) D (rescues G) a b ↔ IsLeast (R P) a ∧ IsGreatest (R P) b := by
    have hscale := scale P (extreme P hp)
    exact and_congr (endpoints_iff hscale a).1.symm (endpoints_iff hscale b).2.symm
  have all (P) (hp : P ∈ S) : ∃ a b, Attested (F P) D (rescues G) a b := by
    obtain ⟨a,b,_,_,left,right⟩ := boundedEndpoints ((F P).program (rescues G))
      (scale P (extreme P hp)) (solvable hK (extreme P hp) _ _)
      ⟨l, fun _ ht => lo.2 (sub P hp ht)⟩ ⟨u, fun _ ht => hi.2 (sub P hp ht)⟩
    exact ⟨a,b,left,right⟩
  have ends (a b : TwoStepLaws (Fin n) → ℝ)
      (w : ∀ P ∈ S, Attested (F P) D (rescues G) (a P) (b P)) :
      IsLeast (a '' (S : Set _)) l ∧ IsGreatest (b '' (S : Set _)) u := by
    have cert (P) (hp : P ∈ S) := (fromData P hp _ _).mp (w P hp)
    have left := lo.1
    have right := hi.1
    simp only [costs, mem_iUnion] at left right
    obtain ⟨P,hP,hl⟩ := left
    obtain ⟨Q,hQ,hu⟩ := right
    refine ⟨⟨⟨P,hP,le_antisymm ((cert P hP).1.2 hl)
      (lo.2 (sub P hP (cert P hP).1.1))⟩, ?_⟩,
      ⟨Q,hQ,le_antisymm (hi.2 (sub Q hQ (cert Q hQ).2.1)) ((cert Q hQ).2.2 hu)⟩, ?_⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact lo.2 (sub p hp (cert p hp).1.1)
    · rintro _ ⟨p,hp,rfl⟩
      exact hi.2 (sub p hp (cert p hp).2.1)
  intro low high
  rw [range]
  constructor
  · intro eq
    choose! a b w using all
    obtain ⟨ha,hb⟩ := ends a b w
    have le := lo.2 hi.1
    have mem : l ∈ Icc low high := by rw [← eq]; exact left_mem_Icc.mpr le
    have le' := mem.1.trans mem.2
    have hl := isLeast_Icc le'
    have hu := isGreatest_Icc le'
    rw [← eq] at hl hu
    rw [← (isLeast_Icc le).unique hl, ← (isGreatest_Icc le).unique hu]
    exact ⟨a,b,w,ha,hb⟩
  · rintro ⟨a,b,w,ha,hb⟩
    obtain ⟨ha',hb'⟩ := ends a b w
    rw [ha'.unique ha, hb'.unique hb]

end WhichStep.Replay.FewTime
