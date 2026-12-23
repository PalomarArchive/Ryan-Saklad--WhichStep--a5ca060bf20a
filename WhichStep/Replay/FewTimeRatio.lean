module

public import WhichStep.Replay.FewTimeCertificates
public import WhichStep.Replay.FewTimeSize
public import WhichStep.Replay.RescueTimeEndpoint

/-! # Polynomial sizes in the explicit tree representation -/

@[expose] public section

namespace WhichStep.Replay.FewTime

open Basic.Sequence (TokenKernel)
open Basic.Feasibility (cofactorLimit_bits)
open RescueTime (ratio_of_dimensions)
open scoped Finset

theorem leaves_le_length {n : ℕ} (m : ℕ) (t : HistoryTree n m) :
    n ^ m ≤ HistoryTree.length m t := by
  induction m with
  | zero => simp [HistoryTree.length]
  | succ m ih =>
    rw [HistoryTree.length, pow_succ']
    have count : n * n ^ m = ∑ _i : Fin n, n ^ m := by simp
    rw [count]
    exact Finset.sum_le_sum fun i _ => (ih (t i).2).trans (Nat.le_add_left _ _)

theorem PairFlow.single {V : Type} [Fintype V] (P : PairFlow V) (K : TokenKernel V)
    (j : ℕ) : Fintype.card (P.unroll K (j + 1)).Labels = 1 := by
  induction j generalizing P with
  | zero => exact Fintype.card_unit
  | succ j ih => exact ih (P.extend K)

private theorem coefficient_bound {V : Type} [Fintype V] [DecidableEq V]
    {K : TokenKernel V} {h h' : List V} {D L B : ℕ}
    (small : D.size ≤ L) (bound : #(group K h h') ≤ B) (P : TwoStepLaws V) (j : ℕ) :
    let F := (initial K h h' P).unroll K j
    ((1 + Fintype.card F.Labels) * D ^ 2).size ≤ (2 + B ^ 2).size + L * 2 := by
  intro F
  have cap : 1 + Fintype.card F.Labels ≤ 2 + B ^ 2 := by
    unfold F
    cases j with
    | zero =>
      change 1 + Fintype.card (group K h h' × group K h h') ≤ _
      rw [Fintype.card_prod, Fintype.card_coe, sq]
      exact Nat.add_le_add (by decide) (Nat.mul_le_mul bound bound)
    | succ j => rw [PairFlow.single]; omega
  rw [Nat.size_le, pow_add, pow_mul]
  exact Nat.mul_lt_mul'' (cap.trans_lt (Nat.lt_size_self _))
    (Nat.pow_lt_pow_left (Nat.size_le.mp small) (by decide))

theorem flowRatio : FlowRatio := by
  classical
  intro n k K hK g G h h' len ne j order n₁ n₂ l r l' r' L B A N H bits
  have two : 2 ≤ n := by
    by_contra! small
    have : Subsingleton (Fin n) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_fin]; omega)
    exact ne (List.ext_getElem len fun _ _ _ => Subsingleton.elim _ _)
  have nL : n ^ (j + 3) ≤ L :=
    (leaves_le_length _ (historyTree k g (j + 3) h)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have base : n ≤ L := (Nat.le_self_pow (by omega) _).trans nL
  have pow : n ^ j ≤ L := (Nat.pow_le_pow_right (by omega) (by omega)).trans nL
  let F := fun P => (initial K h h' P).unroll K j
  have size (P) : (F P).size ≤ A := by
    have sz := program_size l r l' r' P j (by rw [Fintype.card_fin]; exact two)
    simp only [Fintype.card_fin] at sz
    refine sz.trans ?_
    unfold A B
    gcongr
  have dims (P) : 2 * Fintype.card (F P).Eqn + 2 * Fintype.card (F P).Col + 2 ≤ N := by
    have sz := size P
    unfold PairFlow.size at sz
    unfold N
    omega
  have binary (u) : G u = 0 ∨ G u = 1 := by cases e : g u <;> simp [G, e]
  obtain ⟨x,y,eq,lo,hi⟩ := exactFlow hK binary len ne order
  obtain ⟨D,pos,small,scale,check⟩ := flowCertificates (k := k) hK g len ne order
  obtain ⟨a,b,cert,lb,ub⟩ := (check x y).mp eq
  have cap (P) : ((1 + Fintype.card (F P).Labels) * D ^ 2).size ≤ H :=
    coefficient_bound small (group_size l r l' r') P j
  refine ⟨D,x,y,pos,small,lo.2 hi.1,eq,?_,?_,?_⟩
  · obtain ⟨P,hp,rfl⟩ := lb.1
    exact ratio_of_dimensions (cert P hp).1 (scale P hp) (dims P) (cap P)
  · obtain ⟨P,hp,rfl⟩ := ub.1
    exact ratio_of_dimensions (cert P hp).2 (scale P hp) (dims P) (cap P)
  · intro P hp f C m
    refine ⟨size P,cap P,?_,scale P hp,a P,b P,cert P hp,
      lb.2 ⟨P,hp,rfl⟩,ub.2 ⟨P,hp,rfl⟩⟩
    have le : m ≤ N := by
      simp only [m,f,Fintype.card_sum,Fintype.card_empty]
      have := dims P
      unfold F at this
      omega
    exact (cofactorLimit_bits m C).trans
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add (Nat.size_le_size le) (cap P)) le) 1)

end WhichStep.Replay.FewTime
