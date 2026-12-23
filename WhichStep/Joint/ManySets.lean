module

public import WhichStep.Joint.ForwardPass
public import WhichStep.Joint.ManySetsStatement

/-! # One answer for each changed first token, chosen freely -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

namespace ManySets

variable {n : ℕ}

theorem kernel_changed {a : Fin (n + 3)} (ne : a ≠ 0) (b : Fin (n + 3)) :
    kernel n [a] b = if b = 1 ∨ b = 2 then 1 / 2 else 0 :=
  ite_eq_left ⟨a, ne, rfl⟩

theorem kernel_other {h : List (Fin (n + 3))} (out : ¬ ∃ a, a ≠ 0 ∧ h = [a]) (b : Fin (n + 3)) :
    kernel n h b = if b = 0 then 1 else 0 :=
  ite_eq_right out

theorem one_ne_two : (1 : Fin (n + 3)) ≠ 2 := by
  intro eq
  have h := congrArg Fin.val eq
  have one : ((1 : Fin (n + 3)) : ℕ) = 1 :=
    show 1 % (n + 3) = 1 from Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos (n + 1)))
  have two : ((2 : Fin (n + 3)) : ℕ) = 2 :=
    show 2 % (n + 3) = 2 from
      Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos n)))
  rw [one, two] at h
  exact absurd h (by decide)

theorem rows : IsRowStochastic (kernel n) := by
  refine IsRowStochastic.mk (fun h b => ?_) (fun h => ?_)
  · unfold kernel
    split_ifs <;> norm_num
  · by_cases changed : ∃ a, a ≠ 0 ∧ h = [a]
    · obtain ⟨a, ne, rfl⟩ := changed
      simp only [kernel_changed ne]
      rw [← Finset.sum_filter, show (Finset.univ.filter fun b : Fin (n + 3) => b = 1 ∨ b = 2) =
        {1, 2} by ext; simp, Finset.sum_pair one_ne_two]
      norm_num
    · simp only [kernel_other changed]
      rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 3)), ite_eq_left (Finset.mem_univ _)]

theorem factual_other (i : Fin 2) :
    ¬ ∃ a, a ≠ 0 ∧ before [] (record n) i = [a] := by
  rintro ⟨a, ne, eq⟩
  fin_cases i
  · simp [before] at eq
  · simp [before, record] at eq
    exact ne eq.symm

theorem observed : Observed (kernel n) (record n) := by
  intro i
  rw [kernel_other (factual_other i), ite_eq_left (show record n i = 0 from rfl)]
  exact one_pos

/-- The sampler sees the full history. -/
def full (K : TokenKernel (Fin (n + 3))) : View K where
  rep h := h
  len _ := rfl
  fixed _ := rfl
  law _ := rfl

open Classical in
/-- After the changed token `x + 1` answer `1` if `x` is in `S`, otherwise `2`. -/
noncomputable def table (S : Finset (Fin (n + 2))) : List (Fin (n + 3)) → Fin (n + 3) := fun h =>
  if ∃ a, a ≠ 0 ∧ h = [a] then (if ∃ x ∈ S, h = [x.succ] then 1 else 2) else 0

theorem table_changed (S : Finset (Fin (n + 2))) (x : Fin (n + 2)) :
    table S [x.succ] = 1 ↔ x ∈ S := by
  unfold table
  rw [ite_eq_left ⟨x.succ, Fin.succ_ne_zero x, rfl⟩]
  constructor
  · intro eq
    by_contra out
    rw [ite_eq_right] at eq
    · exact one_ne_two eq.symm
    · rintro ⟨y, mem, e⟩
      have same : x = y := Fin.succ_injective _ (List.cons.inj e).1
      exact out (same ▸ mem)
  · exact fun mem => ite_eq_left ⟨x, mem, rfl⟩

theorem table_other (S : Finset (Fin (n + 2))) {h : List (Fin (n + 3))}
    (out : ¬ ∃ a, a ≠ 0 ∧ h = [a]) : table S h = 0 :=
  ite_eq_right out

/-- The table gives permitted answer vectors at every depth. -/
theorem table_vectors (S : Finset (Fin (n + 2))) :
    Forward.Vectors (full (kernel n)) (record n) fun _ => table S := by
  intro m _ h _
  refine ⟨⟨?_, fun i eq => ?_⟩, rfl⟩
  · change 0 < kernel n h (table S h)
    by_cases changed : ∃ a, a ≠ 0 ∧ h = [a]
    · have ne : table S h = 1 ∨ table S h = 2 := by
        unfold table
        rw [ite_eq_left changed]
        split
        · exact .inl rfl
        · exact .inr rfl
      obtain ⟨a, ha, rfl⟩ := changed
      rw [kernel_changed ha, ite_eq_left ne]
      norm_num
    · rw [kernel_other changed, table_other S changed, ite_eq_left rfl]
      exact one_pos
  · have same : h = before [] (record n) i := eq
    rw [same]
    exact table_other S (factual_other i)

/-- The history `x + 1, 1` is reached without a further edit exactly if `x` is in `S`. -/
theorem last_layer (S : Finset (Fin (n + 2))) (x : Fin (n + 2)) :
    (([x.succ, 1] : List (Fin (n + 3))), 0) ∈
      Forward.layer (record n) ({0} : Finset (Fin 2)) 1 (fun _ => table S) 2 ↔ x ∈ S := by
  rw [Forward.layer_eq (T := 2) le_rfl]
  have first {j : ℕ} : (([x.succ] : List (Fin (n + 3))), j) ∈
      Forward.reached (record n) ({0} : Finset (Fin 2)) 1 (table S) 1 ↔ j = 0 := by
    rw [Forward.reached_succ (T := 2) (by decide)]
    constructor
    · rintro ⟨h, i, b, mem, how⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (h, i) = ([], 1) from mem)
      rcases how with ⟨eq, how⟩ | ⟨eq, _⟩
      · obtain ⟨e, _⟩ := Prod.mk.inj eq
        have same : x.succ = b := (List.cons.inj e).1
        rcases how with rfl | rfl
        · exact absurd same (Fin.succ_ne_zero x)
        · refine absurd (same.trans (table_other S ?_)) (Fin.succ_ne_zero x)
          rintro ⟨_, _, e'⟩
          cases e'
      · exact (Prod.mk.inj eq).2
    · rintro rfl
      exact ⟨[], 1, x.succ, rfl, .inr ⟨rfl, by decide, Nat.one_pos⟩⟩
  have second {j : ℕ} : (([x.succ, 1] : List (Fin (n + 3))), j) ∈
      Forward.reached (record n) ({0} : Finset (Fin 2)) 1 (table S) 2 ↔ j = 0 ∧ x ∈ S := by
    rw [Forward.reached_succ (T := 2) (by decide)]
    constructor
    · rintro ⟨h, i, b, mem, how⟩
      have split (e : ([x.succ, 1] : List (Fin (n + 3))) = h ++ [b]) : h = [x.succ] ∧ b = 1 := by
        obtain ⟨e1, e2⟩ := List.append_inj' (show [x.succ] ++ [1] = h ++ [b] from e) rfl
        exact ⟨e1.symm, ((List.cons.inj e2).1).symm⟩
      rcases how with ⟨eq, how⟩ | ⟨_, paid, _⟩
      · obtain ⟨e, rfl⟩ := Prod.mk.inj eq
        obtain ⟨rfl, rfl⟩ := split e
        refine ⟨first.mp mem, ?_⟩
        rcases how with zero | answer
        · exact absurd zero (Fin.succ_ne_zero (0 : Fin (n + 2)))
        · exact (table_changed S x).mp answer.symm
      · exact absurd paid (by decide)
    · rintro ⟨rfl, mem⟩
      exact ⟨[x.succ], 0, 1, first.mpr rfl,
        .inl ⟨rfl, .inr ((table_changed S x).mpr mem).symm⟩⟩
  constructor
  · exact fun mem => (second.mp mem.1).2
  · exact fun mem => ⟨second.mpr ⟨rfl, mem⟩, fun j hj => (second.mp hj).1.le⟩

end ManySets

open ManySets in
theorem many_layers : ManyLayers := by
  intro n
  refine ⟨rows, observed, full (kernel n), fun _ => rfl,
    fun S => Forward.layer (record n) ({0} : Finset (Fin 2)) 1 (fun _ => table S) 2, ?_,
    fun S => ⟨_, table_vectors S, rfl⟩⟩
  intro S S' eq
  ext x
  rw [← last_layer S x, ← last_layer S' x]
  exact iff_of_eq (congrArg (fun R => (([x.succ, 1] : List (Fin (n + 3))), 0) ∈ R) eq)

end WhichStep.Joint
