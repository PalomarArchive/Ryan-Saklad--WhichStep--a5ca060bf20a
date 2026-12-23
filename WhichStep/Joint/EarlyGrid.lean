module

public import WhichStep.Joint.EarlyGridStatement
public import WhichStep.Joint.PassEnvelope
public import WhichStep.Joint.PassGrid

/-! # One independent joint law for all selected groups

Admissible grid marginals are projections of compact polytopes. The area of a
selection lies in the unit interval and depends only on its selected grids.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyGrid

open Basic.Sequence Basic.Probability PassGrid
open Classical

variable {X Z V H : Type} {T m : ℕ}

theorem cost_congr (m : ℕ) (S : Z → Finset X) (z : Z) (y y' : X → Grid m)
    (eq : ∀ x ∈ S z, y x = y' x) : cost m S z y = cost m S z y' := by
  apply congrArg area
  refine Subtype.ext (funext fun j => Finset.sup_congr rfl ?_)
  exact fun i hi => by rw [eq i hi]

theorem cost_range (hm : 0 < m) (S : Z → Finset X) (z : Z) (y : X → Grid m) :
    cost m S z y ∈ Set.Icc (0 : ℝ) 1 := by
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  unfold cost area
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  calc
    _ ≤ ∑ _ : Fin m, (m : ℝ) := Finset.sum_le_sum fun j _ =>
      Nat.cast_le.mpr (Nat.le_of_lt_succ (((join (S z) y).val j).isLt))
    _ = _ := by simp [sq]

theorem mask_profile {f : H → V → ℝ → ℝ} (hf : ∀ h b, IsProfile (f h b)) (A : Finset H) :
    ∀ h b, IsProfile (mask A f h b) := by
  intro h b
  by_cases mem : h ∈ A
  · unfold mask
    simpa only [ite_eq_left mem] using hf h b
  · unfold mask
    simp only [ite_eq_right mem]
    exact ⟨monotoneOn_const, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

variable [Fintype V] {K : TokenKernel V} {s : Fin T → V} {r : Fin T}
  {B : X → Finset (Fin r → V)} {f : (Fin r → V) → V → ℝ → ℝ}

theorem feasible_law (K : TokenKernel V) (s : Fin T → V) (r : Fin T) (m : ℕ)
    (B : X → Finset (Fin r → V)) (f : (Fin r → V) → V → ℝ → ℝ) (x : X) (π : Grid m → ℝ)
    (ok : π ∈ feasible K s r m B f x) : IsProbVec π := by
  obtain ⟨_, hp⟩ := ok
  exact hp.law

private theorem compact_lp {E : Type} [Fintype E] (fit : (Fin r → V) → V → E → Prop) :
    IsCompact {u : (E → ℝ) × (E → (Fin r → V) → V → ℝ) | EnvelopeLP K s r fit u.1 u.2} := by
  let A := (E → ℝ) × (E → (Fin r → V) → V → ℝ)
  have closed : IsClosed {u : A | EnvelopeLP K s r fit u.1 u.2} := by
    have rewrite (u : A) : EnvelopeLP K s r fit u.1 u.2 ↔
        IsProbVec u.1 ∧ (∀ e h b, 0 ≤ u.2 e h b) ∧
        (∀ e h, ∑ b, u.2 e h b = u.1 e) ∧
        (∀ e b, b ≠ s r → u.2 e (past s r) b = 0) ∧
        (∀ h b, K (before [] s r) (s r) * ∑ e, u.2 e h b ≤ K (List.ofFn h) b) ∧
        (∀ e h b, ¬ fit h b e → u.2 e h b = 0) :=
      ⟨fun a => ⟨a.law, a.nonneg, a.total, a.recorded, a.cap, a.cover⟩,
        fun a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩⟩
    simp only [rewrite, IsProbVec, Set.ofPred_and, Set.ofPred_forall]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
    all_goals first | apply isClosed_eq | apply isClosed_le
    all_goals unfold A at *
    all_goals fun_prop
  refine isCompact_Icc.of_isClosed_subset (s := Set.Icc (0 : A) 1) closed ?_
  intro u hu
  exact ⟨⟨hu.law.nonneg, hu.nonneg⟩, hu.law.le_one, fun e h b =>
    (Finset.single_le_sum (fun b _ => hu.nonneg e h b) (Finset.mem_univ b)).trans
      ((hu.total e h).le.trans (hu.law.le_one e))⟩

theorem feasible_compact (K : TokenKernel V) (s : Fin T → V) (r : Fin T) (m : ℕ)
    (B : X → Finset (Fin r → V)) (f : (Fin r → V) → V → ℝ → ℝ) (x : X) :
    IsCompact (feasible K s r m B f x) := by
  have comp := (compact_lp (K := K) (s := s) (r := r)
    (fits (m := m) (mask (B x) f))).image continuous_fst
  convert comp using 1
  ext π
  exact ⟨fun ⟨a, ha⟩ => ⟨(π, a), ha, rfl⟩, by rintro ⟨⟨π, a⟩, ha, rfl⟩; exact ⟨a, ha⟩⟩

variable [Inhabited V]

theorem feasible_nonempty (hm : 0 < m) (hf : ∀ h b, IsProfile (f h b))
    (ne : ∃ q, PosteriorRow K s r q) (x : X) : (feasible K s r m B f x).Nonempty := by
  obtain ⟨q, hq⟩ := ne
  obtain ⟨w, a, ha, -⟩ := hq.envelopes (bounds hm (mask_profile hf (B x))).1 area
  exact ⟨w, a, ha⟩

end WhichStep.Joint.EarlyGrid
