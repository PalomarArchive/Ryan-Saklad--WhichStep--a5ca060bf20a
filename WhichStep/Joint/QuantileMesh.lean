module

public import WhichStep.Joint.GeometricGridStatement
public import WhichStep.Joint.PassEnvelopeThree
public import WhichStep.Replay.AgentWordStatement

/-! # Heights and breakpoints of the three-depth pass profiles

When all kernel entries are multiples of `1/d`, the last varying depth gives the
denominator for the scores. The observed probability at the preceding varying depth
gives the denominator for the quantile breakpoints. Both denominators are at most `d`.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay Basic.Bounds
open Quantile Frequency PassGrid

/-- The integer parts of a table witness the common denominator of its kernel. -/
theorem agentTable_lattice (A : AgentTable) (hD : 0 < A.denominator) :
    ∀ h b, ∃ k : ℕ, A.kernel h b * (A.denominator : ℝ) = k :=
  fun h b => ⟨A.parts h b, div_mul_cancel₀ _ (by exact_mod_cast hD.ne')⟩

namespace Quantile

variable {V : Type} {T d : ℕ} {K : TokenKernel V} {s : Fin T → V}

private theorem max_lattice {x y : ℝ} {e : ℕ} (hx : ∃ k : ℕ, x * (e : ℝ) = k)
    (hy : ∃ k : ℕ, y * (e : ℝ) = k) : ∃ k : ℕ, max x y * (e : ℝ) = k := by
  rcases le_total x y with le | le
  · rwa [max_eq_right le]
  · rwa [max_eq_left le]

private theorem sum_lattice {p : V → ℝ} (lat : ∀ b, ∃ k : ℕ, p b * (d : ℝ) = k)
    (B : Finset V) : ∃ k : ℕ, (∑ b ∈ B, p b) * (d : ℝ) = k := by
  choose k hk using lat
  refine ⟨∑ b ∈ B, k b, ?_⟩
  rw [Finset.sum_mul, Nat.cast_sum]
  exact Finset.sum_congr rfl fun b _ => hk b

variable [Fintype V]

private theorem observed_numerator (hK : IsRowStochastic K) (hs : Observed K s)
    (hD : 0 < d) (lat : ∀ h b, ∃ k : ℕ, K h b * (d : ℝ) = k) (u : Fin T) :
    ∃ a : ℕ, 0 < a ∧ a ≤ d ∧ K (before [] s u) (s u) * (d : ℝ) = a := by
  obtain ⟨a, ea⟩ := lat (before [] s u) (s u)
  have hd : (0 : ℝ) < d := by exact_mod_cast hD
  refine ⟨a, ?_, ?_, ea⟩
  · exact_mod_cast (mul_pos (hs u) hd).trans_eq ea
  · exact_mod_cast ea.symm.trans_le (mul_le_of_le_one_left hd.le ((hK _).le_one _))

private theorem lowerTail_lattice {p w : V → ℝ} {α : ℝ} {a : ℕ} (hp : IsProbVec p)
    (ha : 0 < α) (ha1 : α ≤ 1) (ea : α * (d : ℝ) = a)
    (lat : ∀ b, ∃ k : ℕ, p b * (d : ℝ) = k) (binary : ∀ b, w b = 0 ∨ w b = 1) :
    ∃ k : ℕ, lowerTail p α w * (a : ℝ) = k := by
  classical
  let B := Finset.univ.filter fun b => w b = 1
  have ew : w = (fun b => if b ∈ B then 1 else 0) := by
    funext b
    rcases binary b with e | e <;> simp [B, e]
  obtain ⟨j, hj⟩ := sum_lattice lat B
  have eq : (1 - (1 - ∑ b ∈ B, p b) / α) * (a : ℝ) = (a : ℝ) + j - d := by
    rw [← ea, ← hj]
    field_simp
    ring
  rw [ew, lowerTail_indicator hp ha ha1 B, max_mul_of_nonneg _ _ (Nat.cast_nonneg a),
    zero_mul, eq, ← Nat.cast_add]
  rcases le_total d (a + j) with le | le
  · exact ⟨a + j - d, by
      rw [Nat.cast_sub le, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr le))]⟩
  · exact ⟨0, by rw [max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr le)), Nat.cast_zero]⟩

variable [Nonempty V]

/-- With at most one variable step in a suffix, all bounds at its entrance share a
denominator at most `d`. When a variable step exists this denominator is its observed
numerator, regardless of how many fixed or editable steps precede it in the suffix. -/
theorem passBound_lattice (hK : IsRowStochastic K) (hs : Observed K s)
    (hD : 0 < d) (lat : ∀ h b, ∃ k : ℕ, K h b * (d : ℝ) = k)
    (g : List V → Bool) (D : Finset (Fin T)) {k n : ℕ} (hn : n + k = T)
    (one : ∀ i j : Fin T, n ≤ i.val → n ≤ j.val → Varies K s D i → Varies K s D j → i = j) :
    ∃ e : ℕ, 0 < e ∧ e ≤ d ∧
      (∀ i : Fin T, n ≤ i.val → Varies K s D i → K (before [] s i) (s i) * (d : ℝ) = e) ∧
      ∀ h : List V, h.length = n → ∃ j : ℕ, passBound K s g D k h * (e : ℝ) = j := by
  induction k generalizing n with
  | zero =>
    refine ⟨1, one_pos, hD, fun i hi => by omega, fun h _ => ?_⟩
    rw [passBound_zero]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ k ih =>
    let r : Fin T := ⟨n, by omega⟩
    by_cases hr : Varies K s D r
    · obtain ⟨a, pos, le, ea⟩ := observed_numerator hK hs hD lat r
      refine ⟨a, pos, le, ?_, fun h len => ?_⟩
      · intro i hi vi
        rwa [one i r hi le_rfl vi hr]
      have fixed (i : Fin T) (hi : n + 1 ≤ i.val) : ¬ Varies K s D i := fun vi =>
        (show n < i.val from hi).ne (congrArg Fin.val (one r i le_rfl (by omega) hr vi))
      have binary (b : V) := passBound_zero_or_one (g := g) (k := k) hK hs (by omega)
        fixed (h := h ++ [b]) (by simp [len])
      rw [passBound_run (r := r) len hr.1]
      refine max_lattice ?_ (lowerTail_lattice (hK h) (hs r) ((hK _).le_one _) ea (lat h) binary)
      rcases binary (s r) with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨a, by simp [h1]⟩
    · obtain ⟨e, pos, le, eq, vals⟩ := ih (n := n + 1) (by omega)
        (fun i j hi hj => one i j (by omega) (by omega))
      refine ⟨e, pos, le, ?_, fun h len => ?_⟩
      · intro i hi vi
        have ne : n ≠ i.val := fun h => hr (by rwa [show r = i from Fin.ext h])
        exact eq i (by omega) vi
      have next (b : V) := vals (h ++ [b]) (by simp [len])
      by_cases mem : r ∈ D
      · rw [passBound_edit (r := r) len mem]
        obtain ⟨b, -, eb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          fun b => passBound K s g D k (h ++ [b])
        rw [eb]
        exact next b
      · obtain ⟨b, hb⟩ := exists_allowed hK hs h
        rw [passBound_fixed (r := r) hK hs mem hr len hb]
        exact max_lattice (next _) (next _)

omit [Nonempty V] in
/-- A row quantile at a positive level is one of the scores, including at the pinned row. -/
private theorem row_value (hK : IsRowStochastic K) (hs : Observed K s) (u : Fin T)
    (score : (Fin u → V) → V → ℝ) (x : Fin u → V) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ b, rowQuantile K s u score x t = score x b := by
  classical
  unfold rowQuantile
  split_ifs
  · exact ⟨s u, rfl⟩
  obtain ⟨b, least⟩ := exists_isLeast_level (c := score x) (hK (List.ofFn x))
    (mul_pos (hs u) ht.1) ((mul_le_of_le_one_right (hs u).le ht.2).trans ((hK _).le_one _))
  exact ⟨b, least.csInf_eq⟩

omit [Nonempty V] in
/-- At a fixed score threshold the lower level set has an integer endpoint in units
of the reciprocal of the observed numerator. -/
private theorem row_cut (hK : IsRowStochastic K) (hs : Observed K s)
    (hD : 0 < d) (lat : ∀ h b, ∃ k : ℕ, K h b * (d : ℝ) = k)
    (u : Fin T) {a : ℕ} (ea : K (before [] s u) (s u) * (d : ℝ) = a)
    (score : (Fin u → V) → V → ℝ) (x : Fin u → V) (c : ℝ) :
    ∃ k : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, rowQuantile K s u score x t ≤ c ↔ (a : ℝ) * t ≤ k := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast hD
  have pos : (0 : ℝ) < a := (mul_pos (hs u) hd).trans_eq ea
  by_cases fact : x = past s u
  · subst x
    by_cases le : score (past s u) (s u) ≤ c
    · exact ⟨a, fun t ht => by
        simp [rowQuantile, le, mul_le_of_le_one_right pos.le ht.2]⟩
    · exact ⟨0, fun t ht => by simp [rowQuantile, le, (mul_pos pos ht.1).not_ge]⟩
  obtain ⟨k, hk⟩ := sum_lattice (lat (List.ofFn x)) (Finset.univ.filter fun b => score x b ≤ c)
  refine ⟨k, fun t ht => ?_⟩
  rw [rowQuantile, ite_eq_right fact, scoreQuantile_le_iff (hK _) (mul_pos (hs u) ht.1)
    ((mul_le_of_le_one_right (hs u).le ht.2).trans ((hK _).le_one _)), ← hk, ← ea,
    mul_right_comm _ (d : ℝ) t, mul_le_mul_iff_left₀ hd]

end Quantile

variable {V : Type} [Fintype V] [Nonempty V] {T d : ℕ} {K : TokenKernel V} {s : Fin T → V}

/-- The heights of every profile lie on the same lattice of scores at the second depth. -/
theorem passProfile_heights (hK : IsRowStochastic K) (hs : Observed K s)
    (hD : 0 < d) (lat : ∀ h b, ∃ k : ℕ, K h b * (d : ℝ) = k)
    (g : List V → Bool) (D : Finset (Fin T)) (r u : Fin T)
    (after : ∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) :
    ∃ e : ℕ, 0 < e ∧ e ≤ d ∧
      (∀ i, u < i → Varies K s D i → K (before [] s i) (s i) * (d : ℝ) = e) ∧
      ∀ h b, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ k : ℕ, passProfile K s g D r u h b t * (e : ℝ) = k := by
  classical
  obtain ⟨e, pos, le, eq, vals⟩ := passBound_lattice hK hs hD lat g D
    (n := u.val + 1) (k := T - (u.val + 1)) (by omega) (fun i j hi hj => after i j hi hj)
  refine ⟨e, pos, le, fun i hi => eq i hi, fun h b t ht => ?_⟩
  unfold passProfile
  by_cases ne : (profileStarts K s D r u h b).Nonempty
  · simp only [dite_eq_left ne]
    obtain ⟨x, -, ex⟩ := Finset.exists_mem_eq_sup' ne
      fun x => rowQuantile K s u (answerScore K s g D u) x t
    obtain ⟨a, ea⟩ := row_value hK hs u (answerScore K s g D u) x ht
    rw [ex, ea, answerScore]
    exact max_lattice (vals _ (by simp)) (vals _ (by simp))
  · exact ⟨0, by simp [ne]⟩

/-- All lower level sets are initial intervals with cuts on the grid of the observed
numerator at `u`. This applies to arbitrary later scores. -/
theorem passProfile_cuts (hK : IsRowStochastic K) (hs : Observed K s)
    (hD : 0 < d) (lat : ∀ h b, ∃ k : ℕ, K h b * (d : ℝ) = k)
    (g : List V → Bool) (D : Finset (Fin T)) (r u : Fin T) :
    ∃ a : ℕ, 0 < a ∧ a ≤ d ∧ K (before [] s u) (s u) * (d : ℝ) = a ∧
      ∀ h b c, ∃ k : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        passProfile K s g D r u h b t ≤ c ↔ (a : ℝ) * t ≤ k := by
  classical
  obtain ⟨a, pos, le, ea⟩ := observed_numerator hK hs hD lat u
  refine ⟨a, pos, le, ea, fun h b c => ?_⟩
  have ha : (0 : ℝ) < a := by exact_mod_cast pos
  unfold passProfile
  by_cases ne : (profileStarts K s D r u h b).Nonempty
  · simp only [dite_eq_left ne]
    choose k hk using fun x => row_cut hK hs hD lat u ea (answerScore K s g D u) x c
    obtain ⟨x, hx, min⟩ := Finset.exists_min_image _ k ne
    refine ⟨k x, fun t ht => ⟨fun low => ?_, fun bound => ?_⟩⟩
    · exact (hk x t ht).mp ((Finset.le_sup' _ hx).trans low)
    · exact Finset.sup'_le _ _ fun y hy =>
        (hk y t ht).mpr (bound.trans (Nat.cast_le.mpr (min y hy)))
  · simp only [dite_eq_right ne]
    by_cases hc : 0 ≤ c
    · exact ⟨a, fun t ht => iff_of_true hc (mul_le_of_le_one_right ha.le ht.2)⟩
    · exact ⟨0, fun t ht => by simp [hc, (mul_pos ha ht.1).not_ge]⟩

/-- At three variable depths a common input denominator controls the smallest positive
height and the width of the final plateau of every pass profile. -/
theorem quantileMesh (hK : IsRowStochastic K) (hs : Observed K s)
    (hD : 0 < d) (lattice : ∀ h b, ∃ k : ℕ, K h b * (d : ℝ) = k)
    (g : List V → Bool) (D : Finset (Fin T)) (r u : Fin T)
    (after : ∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j)
    (h : Fin r → V) (b : V) :
    GeometricGrid.IsMesh d (passProfile K s g D r u h b) := by
  let p := passProfile K s g D r u h b
  have hp : IsProfile p := passProfile_valid hK hs h b
  have hd : (0 : ℝ) < d := by exact_mod_cast hD
  refine ⟨hp, ?_, ?_⟩
  · intro t ht pt
    obtain ⟨e, pos, le, -, vals⟩ := passProfile_heights hK hs hD lattice g D r u after
    obtain ⟨k, ek⟩ := vals h b t ht
    have posk : 0 < k := by exact_mod_cast (mul_pos pt (show (0 : ℝ) < e by positivity)).trans_eq ek
    apply (div_le_iff₀ hd).mpr
    exact (show (1 : ℝ) ≤ k by exact_mod_cast posk).trans (ek.symm.trans_le
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) pt.le))
  · intro t ht
    have t0 : 0 < t := lt_of_le_of_lt (sub_nonneg.mpr ((div_le_self zero_le_one
      (show (1 : ℝ) ≤ d by exact_mod_cast hD)))) ht.1
    have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨t0, ht.2⟩
    have top : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    refine le_antisymm (hp.1 ht' top ht.2) ?_
    obtain ⟨a, pos, le, -, cuts⟩ := passProfile_cuts hK hs hD lattice g D r u
    obtain ⟨k, cut⟩ := cuts h b (p t)
    have low := (cut t ht').mp le_rfl
    have tail := (mul_lt_mul_of_pos_left ht.1 (show (0 : ℝ) < a by positivity)).trans_le low
    have gap : (a : ℝ) * (1 / (d : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, mul_one]
      exact (div_le_one hd).mpr (Nat.cast_le.mpr le)
    have lt : (a : ℝ) < (k : ℝ) + 1 := by rw [mul_sub, mul_one] at tail; linarith
    have nat : a < k + 1 := by exact_mod_cast lt
    exact (cut 1 top).mpr (by rw [mul_one]; exact Nat.cast_le.mpr (by omega))

end WhichStep.Joint
