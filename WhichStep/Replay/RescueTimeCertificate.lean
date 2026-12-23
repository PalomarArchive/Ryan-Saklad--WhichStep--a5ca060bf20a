module

public import WhichStep.Replay.RescueTimeCertificateStatement
public import WhichStep.Replay.RescueTimeLinearStatement

/-! # Exact optimality witnesses for rescue linear programs -/

@[expose] public section

namespace WhichStep.Replay.RescueTime

open Matrix
open Basic.Feasibility (LinearProgram LinearObjectiveCertificate boundedLinearOptimum cofactorLimit
  cofactorLimit_bits isClosed_integral_objective)

universe u v

variable {J : Type u} {E : Type v} {D C : ℕ} {P : LinearProgram J E Empty ℝ}

/-- A common denominator for the third-step coefficients, including the
costs at all remaining depths. -/
theorem ProgramData.commonScale {r B : ℕ} (data : ProgramData D r B P) (hd : 0 < D) :
    CommonScale P (D * D ^ r) ((B ^ 2 + 1) * (D * D ^ r)) := by
  obtain ⟨ha,hb,hc⟩ := data
  have le : D * D ^ r ≤ (B ^ 2 + 1) * (D * D ^ r) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by positivity,le,fun i j => ?_,fun i => ?_,fun j => ?_⟩
  · rcases ha i j with e|e|e
    · exact ⟨-(D * D ^ r : ℕ),by simp [e],by rw [Int.natAbs_neg,Int.natAbs_natCast]; exact le⟩
    · exact ⟨0,by simp [e],by simp⟩
    · exact ⟨(D * D ^ r : ℕ),by simp [e],by rw [Int.natAbs_natCast]; exact le⟩
  · obtain ⟨z,eq,sz⟩ := hb i
    refine ⟨z * (D ^ r : ℕ),?_,?_⟩
    · push_cast
      rw [eq]
      ring
    · rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact (Nat.mul_le_mul_right _ sz).trans le
  · obtain ⟨z,eq,sz⟩ := hc j
    refine ⟨z * (D : ℤ),?_,?_⟩
    · push_cast
      rw [eq]
      ring
    · rw [Int.natAbs_mul,Int.natAbs_natCast]
      refine (Nat.mul_le_mul_right _ sz).trans ?_
      rw [show B ^ 2 * D ^ r * D = B ^ 2 * (D * D ^ r) by ring]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)

variable [DecidableEq J]

private theorem scale_rows (scale : CommonScale P D C) {s : ℝ}
    (sign : s = 1 ∨ s = -1) :
    ∃ (A : Matrix (E ⊕ E ⊕ Empty ⊕ J) J ℤ) (b : E ⊕ E ⊕ Empty ⊕ J → ℤ) (c : J → ℤ),
      (∀ i j, (A i j).natAbs ≤ C) ∧ (∀ i, (b i).natAbs ≤ C) ∧ (∀ j, (c j).natAbs ≤ C) ∧
      (∀ i j, (A i j : ℝ) = D * P.inequalityRows i j) ∧
      (∀ i, (b i : ℝ) = D * P.inequalityRhs i) ∧ (∀ j, (c j : ℝ) = D * (s * P.cost j)) := by
  obtain ⟨_,le,ha,hb,hc⟩ := scale
  choose A ea sa using ha
  choose b eb sb using hb
  choose c ec sc using hc
  let H : Matrix (E ⊕ E ⊕ Empty ⊕ J) J ℤ := Matrix.of
    (Sum.elim A (Sum.elim (fun i j => -A i j)
      (Sum.elim Empty.elim (fun i j => if i = j then -(D : ℤ) else 0))))
  let r : E ⊕ E ⊕ Empty ⊕ J → ℤ :=
    Sum.elim b (Sum.elim (fun i => -b i) (fun _ => 0))
  refine ⟨H,r,fun j => if s = 1 then c j else -c j,?_,?_,?_,?_,?_,?_⟩
  · rintro (e|e|e|e) j
    · exact sa e j
    · simpa [H] using sa e j
    · exact e.elim
    · change (if e = j then -(D : ℤ) else 0).natAbs ≤ C
      split <;> simp [le]
  · rintro (e|e|e|e) <;> simp [r,sb]
  · intro j
    split <;> simp [sc]
  · rintro (e|e|e|e) j
    · exact (ea e j).symm.trans (mul_comm _ _)
    · change ((-A e j : ℤ) : ℝ) = D * -P.eqRow e j
      rw [Int.cast_neg,← ea,mul_neg,mul_comm]
    · exact e.elim
    · change ((if e = j then -(D : ℤ) else 0 : ℤ) : ℝ) =
        D * -((1 : Matrix J J ℝ) e j)
      rw [Matrix.one_apply]
      split <;> simp
  · rintro (e|e|e|e)
    · exact (eb e).symm.trans (mul_comm _ _)
    · change ((-b e : ℤ) : ℝ) = D * -P.eqRhs e
      rw [Int.cast_neg,← eb,mul_neg,mul_comm]
    · exact e.elim
    · simp [LinearProgram.inequalityRhs,r]
  · intro j
    rcases sign with rfl|rfl <;> norm_num [← ec,mul_comm]

variable [Fintype J] [Fintype E]

omit [Fintype E] in
private theorem scaled_fit {A : Matrix (E ⊕ E ⊕ Empty ⊕ J) J ℤ}
    {b : E ⊕ E ⊕ Empty ⊕ J → ℤ} (hd : 0 < D)
    (ha : ∀ i j, (A i j : ℝ) = D * P.inequalityRows i j)
    (hb : ∀ i, (b i : ℝ) = D * P.inequalityRhs i) (x : J → ℝ) :
    A.map (Int.castRingHom ℝ) *ᵥ x ≤ (fun i => (b i : ℝ)) ↔ P.IsFeasible x := by
  rw [LinearProgram.isFeasible_iff_inequalityRows]
  refine forall_congr' fun i => ?_
  change (∑ j, (A i j : ℝ) * x j) ≤ (b i : ℝ) ↔ _
  simp only [ha,hb,mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_iff_right₀ (by positivity : 0 < (D : ℝ))

omit [Fintype E] [DecidableEq J] in
private theorem scaled_value {s : ℝ} {c : J → ℤ}
    (hc : ∀ j, (c j : ℝ) = D * (s * P.cost j)) (x : J → ℝ) :
    (fun j => (c j : ℝ)) ⬝ᵥ x = D * (s * (P.cost ⬝ᵥ x)) := by
  simp only [dotProduct,hc,mul_assoc,Finset.mul_sum]

omit [DecidableEq J] in
/-- An equality program with a common denominator has closed objective image. -/
theorem CommonScale.isClosed (scale : CommonScale P D C) : IsClosed P.values := by
  classical
  obtain ⟨A,b,c,ha,_,hc,ea,eb,ec⟩ := scale_rows scale (s := 1) (.inl rfl)
  have h := (isClosed_integral_objective A b c ha hc).preimage
    (show Continuous (fun t : ℝ => (D : ℝ) * t) from continuous_const.mul continuous_id)
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast scale.1.ne'
  convert h using 1
  ext t
  change (∃ x, P.IsFeasible x ∧ P.cost ⬝ᵥ x = t) ↔
    ∃ x, A.map (Int.castRingHom ℝ) *ᵥ x ≤ (fun i => (b i : ℝ)) ∧
      (fun j => (c j : ℝ)) ⬝ᵥ x = D * t
  simp only [scaled_fit scale.1 ea eb,scaled_value ec,one_mul,mul_right_inj' hd]

omit [DecidableEq J] in
private theorem convert_dot {d : ℤ} (hd : 0 < d) {a : J → ℤ} {z : J → ℝ}
    (ha : ∀ j, (a j : ℝ) = D * z j) (p : J → ℤ) :
    ((a ⬝ᵥ p : ℤ) : ℝ) = (D : ℝ) * (d * (z ⬝ᵥ (fun j => (p j : ℝ) / d))) := by
  simp only [dotProduct,Int.cast_sum,Int.cast_mul,ha,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- An attained endpoint has bounded rational primal and dual witnesses. -/
theorem signedOptimum (P : LinearProgram J E Empty ℝ) (scale : CommonScale P D C)
    {s v : ℝ} (sign : s = 1 ∨ s = -1) (mem : v ∈ P.values)
    (optimal : ∀ z ∈ P.values, s * z ≤ s * v) : EndpointWitness P C s v := by
  obtain ⟨A,b,c,ha,hb,hc,ea,eb,ec⟩ := scale_rows scale sign
  obtain ⟨x,hx,rfl⟩ := mem
  have hd : 0 < (D : ℝ) := by exact_mod_cast scale.1
  have best : ∀ z, A.map (Int.castRingHom ℝ) *ᵥ z ≤ (fun i => (b i : ℝ)) →
      (fun j => (c j : ℝ)) ⬝ᵥ z ≤ (fun j => (c j : ℝ)) ⬝ᵥ x := by
    intro z hz
    rw [scaled_value ec,scaled_value ec]
    exact mul_le_mul_of_nonneg_left
      (optimal _ ⟨z,(scaled_fit scale.1 ea eb z).mp hz,rfl⟩) hd.le
  obtain ⟨d,p,q,pd,bd,bp,bq,pfit,qfit,gap⟩ :=
    boundedLinearOptimum A b c C (scale.1.trans_le scale.2.1) ha hb hc x hx.nonneg
      ((scaled_fit scale.1 ea eb x).mpr hx) best
  let u := fun j => (p j : ℝ) / d
  let y := fun i => (q i : ℝ) / d
  have pos : 0 < (d : ℝ) := by exact_mod_cast pd
  have feasible : P.IsFeasible u := by
    rw [LinearProgram.isFeasible_iff_inequalityRows]
    intro i
    have t : ((A i ⬝ᵥ p : ℤ) : ℝ) ≤ (d : ℝ) * (b i : ℝ) := by
      exact_mod_cast (show A i ⬝ᵥ p ≤ d * b i from pfit i)
    rw [convert_dot pd (ea i),eb,mul_left_comm (d : ℝ),mul_le_mul_iff_right₀ hd,
      mul_le_mul_iff_right₀ pos] at t
    exact t
  have dual : y ᵥ* P.inequalityRows = s • P.cost := by
    funext j
    have t : (((fun i => A i j) ⬝ᵥ q : ℤ) : ℝ) = (d : ℝ) * (c j : ℝ) := by
      rw [dotProduct_comm]
      exact_mod_cast (show q ⬝ᵥ (fun i => A i j) = d * c j from congrFun qfit j)
    rw [convert_dot pd (fun i => ea i j), ec, mul_left_comm (d : ℝ),
      mul_right_inj' hd.ne',mul_right_inj' pos.ne',dotProduct_comm] at t
    exact t
  have balance : (s • P.cost) ⬝ᵥ u = y ⬝ᵥ P.inequalityRhs := by
    have t : ((c ⬝ᵥ p : ℤ) : ℝ) = ((b ⬝ᵥ q : ℤ) : ℝ) := by rw [gap,dotProduct_comm]
    rw [convert_dot pd ec,convert_dot pd eb,mul_right_inj' hd.ne',
      mul_right_inj' pos.ne',dotProduct_comm P.inequalityRhs] at t
    exact t
  have cert : LinearObjectiveCertificate P.inequalityRows P.inequalityRhs (s • P.cost)
      ((s • P.cost) ⬝ᵥ u) y :=
    ⟨fun i => div_nonneg (by exact_mod_cast (bq i).1) pos.le,dual,balance.symm⟩
  have ge := cert.le_of_fit (LinearProgram.isFeasible_iff_inequalityRows.mp hx)
  rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at ge
  have equality : s * (P.cost ⬝ᵥ u) = s * (P.cost ⬝ᵥ x) :=
    le_antisymm (optimal _ ⟨u,feasible,rfl⟩) ge
  have sn : s ≠ 0 := by rcases sign with rfl|rfl <;> norm_num
  refine ⟨d,p,q,pd,bd,bp,bq,feasible,mul_left_cancel₀ sn equality,?_⟩
  rw [smul_dotProduct,smul_eq_mul,equality] at cert
  exact cert

/-- The two parts of a witness prove feasibility and bound every feasible value. -/
theorem EndpointWitness.bounds {s v : ℝ} (cert : EndpointWitness P C s v) :
    v ∈ P.values ∧ ∀ z ∈ P.values, s * z ≤ s * v := by
  obtain ⟨d,p,q,_,_,_,_,fit,cost,dual⟩ := cert
  refine ⟨⟨_,fit,cost⟩,?_⟩
  rintro z ⟨x,hx,rfl⟩
  simpa only [smul_dotProduct,smul_eq_mul] using
    dual.le_of_fit (LinearProgram.isFeasible_iff_inequalityRows.mp hx)

/-- A certified endpoint has a rational representation with polynomially
many bits in the dimensions and the size of the scaled coefficients. -/
theorem EndpointWitness.ratio {s v : ℝ} (cert : EndpointWitness P C s v)
    (scale : CommonScale P D C) :
    let N := Fintype.card (E ⊕ E ⊕ Empty ⊕ J) + Fintype.card J + 1 + 1
    let bits := (N.size + C.size) * N + 1
    ∃ a b : ℤ, 0 < b ∧ (a : ℝ) = b * v ∧ a.natAbs.size ≤ bits ∧ b.natAbs.size ≤ bits := by
  obtain ⟨d,p,_,pd,bd,bp,_,_,cost,_⟩ := cert
  obtain ⟨pos,le,_,_,hc⟩ := scale
  choose c ec sc using hc
  let n := Fintype.card (E ⊕ E ⊕ Empty ⊕ J) + Fintype.card J + 1
  have cap : cofactorLimit (n + 1) C = (n + 1) * (C * cofactorLimit n C) := by
    rw [cofactorLimit,cofactorLimit,Nat.factorial_succ,pow_succ]
    ring
  have size (z : ℤ) (hz : z.natAbs ≤ (n + 1) * (C * cofactorLimit n C)) :
      z.natAbs.size ≤ ((n + 1).size + C.size) * (n + 1) + 1 :=
    (Nat.size_le_size (hz.trans_eq cap.symm)).trans (cofactorLimit_bits _ _)
  refine ⟨c ⬝ᵥ p,(D : ℤ) * d,by positivity,?_,size _ ?_,size _ ?_⟩
  · have cv (j) : (c j : ℝ) = D * P.cost j := (ec j).symm.trans (mul_comm _ _)
    rw [convert_dot pd cv,cost,Int.cast_mul,Int.cast_natCast,mul_assoc]
  · calc
      _ ≤ ∑ j, (c j * p j).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _j : J, C * cofactorLimit n C := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (sc j) (bp j).2
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by unfold n; omega)
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul le bd).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem endpoints_iff (scale : CommonScale P D C) (v : ℝ) :
    (IsLeast P.values v ↔ EndpointWitness P C (-1) v) ∧
      (IsGreatest P.values v ↔ EndpointWitness P C 1 v) := by
  constructor
  · refine ⟨fun h => signedOptimum P scale (.inr rfl) h.1 ?_,fun w => ?_⟩
    · intro z hz
      simpa using h.2 hz
    · exact ⟨w.bounds.1,fun z hz => by simpa using w.bounds.2 z hz⟩
  · refine ⟨fun h => signedOptimum P scale (.inl rfl) h.1 ?_,fun w => ?_⟩
    · intro z hz
      simpa using h.2 hz
    · exact ⟨w.bounds.1,fun z hz => by simpa using w.bounds.2 z hz⟩

theorem boundedEndpoints (P : LinearProgram J E Empty ℝ) (scale : CommonScale P D C)
    (sol : P.IsSolvable) (lo : BddBelow P.values) (hi : BddAbove P.values) :
    ∃ low high, IsLeast P.values low ∧ IsGreatest P.values high ∧
      EndpointWitness P C (-1) low ∧ EndpointWitness P C 1 high := by
  obtain ⟨x,hx⟩ := sol
  have ne : P.values.Nonempty := ⟨_,x,hx,rfl⟩
  have left := scale.isClosed.isLeast_csInf ne lo
  have right := scale.isClosed.isGreatest_csSup ne hi
  exact ⟨_,_,left,right,(endpoints_iff scale _).1.mp left,(endpoints_iff scale _).2.mp right⟩

/-- Both endpoints of a bounded nonempty rescue LP have short rational
witnesses, and a witness proves the corresponding endpoint over the reals. -/
theorem rescueOptimalityCertificates : RescueOptimalityCertificates.{u,v} := by
  intro J E _ _ _ P D C scale
  exact ⟨endpoints_iff scale,boundedEndpoints P scale⟩

end WhichStep.Replay.RescueTime
