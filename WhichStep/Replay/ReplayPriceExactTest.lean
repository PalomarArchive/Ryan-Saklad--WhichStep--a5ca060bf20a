module

public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Replay.BlameCorollaries
public import WhichStep.Replay.ReplayPriceExactTestStatement

/-! # When can a step draw afresh? -/

@[expose] public section

namespace WhichStep.Replay

open Set
open Basic.Bounds (nominal_mem_envelope rowEnvelope)
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u

variable {V : Type u} [Fintype V] {T : ℕ} {K J : TokenKernel V} {s : Fin T → V}
  {g : List V → ℝ} {r : Fin T} {α : ℕ → ℝ} {h : List V} {n : ℕ}

private abbrev AllowedAt (K : TokenKernel V) (α : ℕ → ℝ) (J : TokenKernel V) :=
  ∀ h, J h ∈ rowEnvelope (K h) (α h.length)

omit [Fintype V] in
private theorem child_eq {u : List V} {b c : V} (hb : h ++ [b] <+: u)
    (hc : h ++ [c] <+: u) : b = c := by
  have len : (h ++ [b]).length = (h ++ [c]).length := by simp
  simpa using (List.prefix_of_prefix_length_le hb hc len.le).eq_of_length len

private theorem one_row_value {P L : TokenKernel V} (here : L h = P h)
    (after : ∀ u : List V, h.length < u.length → L u = J u) :
    value L g (n + 1) h = value P (value J g n) 1 h := by
  rw [value_one_step, value_one_step, here]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [value_at_end, value_congr (K := L) (K' := J) _ _ _ ?_]
  intro u pre _
  exact after u ((by simp : h.length < (h ++ [b]).length).trans_le pre.length_le)

private theorem redraw_here (hK : IsRowStochastic K) (pos : ∀ i, 0 < α i) (le : ∀ i, α i ≤ 1)
    (len : h.length = r.val) :
    (∀ J, AllowedAt K α J → value J g (n + 1) h = value (rerunAt K J r) g (n + 1) h) ↔
      RedrawTest K α g n 0 h := by
  classical
  have all (P J : TokenKernel V) : value (rerunAt P J r) g (n + 1) h =
      value P (value J g n) 1 h :=
    one_row_value (ite_eq_left len) (fun _ gt => ite_eq_right (by omega))
  have iff : (∀ J, AllowedAt K α J →
      value J g (n + 1) h = value (rerunAt K J r) g (n + 1) h) ↔
      ∀ J, AllowedAt K α J → Settled K α (value J g n) 1 h := by
    constructor
    · intro ok J adj
      by_contra bad
      have gap := (blameCases hK pos le (value J g n) 1 h).2 bad
      obtain ⟨P, pp, eq⟩ := exists_rows_of_mem_Icc hK pos le (value J g n) 1 h
        (left_mem_Icc.mpr (gap.1.trans gap.2).le)
      have valid : AllowedAt K α (rerunAt P J r) := by
        intro u
        unfold rerunAt
        split
        · exact pp u
        · exact adj u
      have switch : rerunAt K (rerunAt P J r) r = rerunAt K J r := by
        funext u
        by_cases e : u.length = r.val <;> simp [rerunAt, e]
      have same := ok _ valid
      rw [switch, all, all, eq] at same
      exact gap.1.ne same
    · intro settled J adj
      have bounds := value_mem_Icc (K := K) (α := α) (c := J) (value J g n) 1 h
        fun u _ _ => adj u
      obtain ⟨low, high⟩ := (blameCases hK pos le _ _ _).1 (settled J adj)
      rw [low, high, Icc_self, mem_singleton_iff] at bounds
      rw [all, one_row_value (L := J) (P := J) (J := J) rfl (fun _ _ => rfl)]
      exact bounds
  rw [iff, RedrawTest]
  constructor
  · intro ok
    refine or_iff_not_imp_left.mpr ?_
    intro uncertain b c ne hb hc
    have range (u : List V) := (worst_le_value hK pos le g n u).trans
      (value_le_best hK pos le g n u)
    obtain ⟨B, bb, high⟩ := exists_rows_of_mem_Icc hK pos le g n (h ++ [b])
      (right_mem_Icc.mpr (range _))
    obtain ⟨C, cc, low⟩ := exists_rows_of_mem_Icc hK pos le g n (h ++ [c])
      (left_mem_Icc.mpr (range _))
    let J : TokenKernel V := fun u => if h ++ [b] <+: u then B u else C u
    have valid : AllowedAt K α J := by
      intro u
      unfold J
      split
      · exact bb u
      · exact cc u
    have equal := (((settled_succ_iff hK _ 0 h).mp (ok J valid)).1.resolve_left uncertain)
      b c hb hc
    have left : value J g n (h ++ [b]) = value B g n (h ++ [b]) :=
      value_congr _ _ _ fun _ pre _ => ite_eq_left pre
    have right : value J g n (h ++ [c]) = value C g n (h ++ [c]) :=
      value_congr _ _ _ fun _ pre _ => ite_eq_right fun other => ne (child_eq other pre)
    rw [value_at_end, value_at_end, left, right, high, low] at equal
    exact equal.le
  · intro test J adj
    refine (settled_succ_iff hK _ 0 h).mpr ⟨?_, by intros b _ k y hk; omega⟩
    rcases test with certain | test
    · exact .inl certain
    right
    intro b c hb hc
    rw [value_at_end, value_at_end]
    by_cases ne : b = c
    · rw [ne]
    have bounds (b : V) := value_mem_Icc (K := K) (α := α) (c := J) g n (h ++ [b])
      fun u _ _ => adj u
    exact le_antisymm ((bounds b).2.trans ((test b c ne hb hc).trans (bounds c).1))
      ((bounds c).2.trans ((test c b (Ne.symm ne) hc hb).trans (bounds b).1))

private theorem redraw_before (hK : IsRowStochastic K) (pos : ∀ i, 0 < α i)
    (le : ∀ i, α i ≤ 1) (d : ℕ) (len : h.length + d = r.val) :
    (∀ J, AllowedAt K α J →
      value J g (n + 1 + d) h = value (rerunAt K J r) g (n + 1 + d) h) ↔
    RedrawTest K α g n d h := by
  classical
  induction d generalizing h with
  | zero => exact redraw_here hK pos le (by omega)
  | succ d ih =>
    have now : h.length ≠ r.val := by omega
    have next (b : V) := ih (h := h ++ [b]) (by simp; omega)
    rw [RedrawTest]
    constructor
    · intro passed b hb
      apply (next b).mp
      intro J valid
      let L : TokenKernel V := fun u => if h ++ [b] <+: u then J u else K u
      have allowed : AllowedAt K α L := by
        intro u
        unfold L
        split
        · exact valid u
        · exact nominal_mem_envelope _ (hK u) (pos _) (le _)
      have here : L h = K h := by
        refine ite_eq_right fun pre => ?_
        have := pre.length_le
        simp at this
      have test := passed L allowed
      rw [← Nat.add_assoc, value_one_step, value_one_step,
        show rerunAt K L r h = L h from ite_eq_right now, here] at test
      have diff := sub_eq_zero.mpr test
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b] at diff
      · have left : value L g (n + 1 + d) (h ++ [b]) = value J g (n + 1 + d) (h ++ [b]) :=
          value_congr _ _ _ fun _ pre _ => ite_eq_left pre
        have right : value (rerunAt K L r) g (n + 1 + d) (h ++ [b]) =
            value (rerunAt K J r) g (n + 1 + d) (h ++ [b]) := by
          refine value_congr _ _ _ fun u pre _ => ?_
          simp [rerunAt, L, pre]
        rw [left, right, ← mul_sub] at diff
        exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left hb.ne')
      · intro c _ ne
        have eq : value L g (n + 1 + d) (h ++ [c]) =
            value (rerunAt K L r) g (n + 1 + d) (h ++ [c]) := by
          refine value_congr _ _ _ fun u pre _ => ?_
          have skip : ¬ h ++ [b] <+: u := fun bad => ne (child_eq pre bad)
          simp [rerunAt, L, skip]
        rw [eq, sub_self]
      · simp
    · intro passed J valid
      rw [← Nat.add_assoc, value_one_step, value_one_step,
        show rerunAt K J r h = J h from ite_eq_right now]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases (hK.nonneg h b).eq_or_lt with zero | hb
      · have bound := ((valid h).1 b).2
        rw [← zero, zero_div] at bound
        simp [le_antisymm bound ((valid h).1 b).1]
      rw [(next b).mpr (passed b hb) _ valid]

theorem replayPriceIntervalTest : ReplayPriceIntervalTest.{u} := by
  intro V _ K hK T s pos g t a r lt
  have len : (before [] s t ++ [a]).length + (r - (t + 1)) = r.val := by
    simp only [List.length_append, List.length_singleton, length_before_nil]
    omega
  have test := redraw_before (g := g) (n := T - (r + 1)) (r := r)
    hK (taken_pos pos) (taken_le_one hK s) _ len
  rw [show T - (r + 1) + 1 + (r - (t + 1)) = T - (t + 1) by omega] at test
  exact test

end WhichStep.Replay
