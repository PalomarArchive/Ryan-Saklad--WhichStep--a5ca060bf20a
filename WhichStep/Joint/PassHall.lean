module

public import WhichStep.Basic.Testing
public import WhichStep.Joint.PassHallStatement

/-! # Elimination of the answer variables by finite Strassen transport

At a history, the mass that needs routing is the observed probability times the
distribution on envelopes. A single unconstrained extra source routes all unused
capacity. The remaining flows have precisely the support and marginals of the LP.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Basic.Testing Finset

variable {V E : Type} [Fintype V] [Fintype E]

/-- A finite transportation problem with exact supplies and upper bounds on demand.
The extra source sends only the capacity left unused by the actual supplies. -/
theorem transport_caps_iff (R : E → V → Prop) [DecidableRel R] (p : E → ℝ) (q : V → ℝ)
    (pn : ∀ e, 0 ≤ p e) (qn : ∀ b, 0 ≤ q b) :
    (∃ J : E → V → ℝ, (∀ e b, 0 ≤ J e b) ∧ (∀ e, ∑ b, J e b = p e) ∧
      (∀ b, ∑ e, J e b ≤ q b) ∧ IsSupportedOnRel R J) ↔
    ∀ S : Finset E, (∑ e ∈ S, p e) ≤ ∑ b ∈ relationImage R S, q b := by
  classical
  constructor
  · rintro ⟨J, nn, row, cap, support⟩ S
    have joint : IsCoupling p (fun b => ∑ e, J e b) J := ⟨nn, row, fun _ => rfl⟩
    exact (relation_coupling_hall R joint support S).trans (sum_le_sum fun b _ => cap b)
  intro hall
  let D := (∑ b, q b) - ∑ e, p e
  have unused : 0 ≤ D := sub_nonneg.mpr ((hall univ).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => qn b))
  let P (x : Option E) := x.elim' D p
  let allowed (x : Option E) (b : V) : Prop := x.elim' True fun e => R e b
  have pos (x : Option E) : 0 ≤ P x := by cases x with
    | none => exact unused
    | some e => exact pn e
  have mass : ∑ x, P x = ∑ b, q b := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  have enlarged (T : Finset (Option E)) :
      (∑ x ∈ T, P x) ≤ ∑ b ∈ relationImage allowed T, q b := by
    by_cases h : none ∈ T
    · have all : relationImage allowed T = univ :=
        eq_univ_of_forall fun b => mem_filter.mpr ⟨mem_univ _, none, h, trivial⟩
      rw [all, ← mass]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => pos x
    · have left : (∑ x ∈ T, P x) = ∑ e ∈ T.eraseNone, p e := by
        rw [sum_eraseNone]
        refine sum_congr rfl fun x hx => ?_
        cases x with
        | none => exact False.elim (h hx)
        | some e => rfl
      rw [left]
      refine (hall T.eraseNone).trans (sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => qn b)
      intro b hb
      obtain ⟨_, e, he, ok⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_univ _, some e, mem_eraseNone.mp he, ok⟩
  obtain ⟨J, law, support⟩ :=
    (finite_relation_coupling_iff_hall allowed P q pos qn mass).mpr enlarged
  refine ⟨fun e => J (some e), fun e => law.nonneg _, fun e => law.row _, ?_,
    fun e b bad => support (some e) b bad⟩
  intro b
  rw [← law.col, Fintype.sum_option]
  exact le_add_of_nonneg_left (law.nonneg _ _)

theorem passHall : PassHall := by
  classical
  intro V E _ _ T K hK s hs r fits w
  let α := K (before [] s r) (s r)
  have pos : 0 < α := hs r
  let R := hallAllowed s r fits
  let p := fun e => α * w e
  let q := fun h : Fin r → V => K (List.ofFn h)
  have transport (law : IsProbVec w) (h : Fin r → V) :=
    transport_caps_iff (R h) p (q h) (fun e => mul_nonneg pos.le (law.nonneg e))
      (hK (List.ofFn h)).nonneg
  constructor
  · rintro ⟨x, lp⟩
    refine ⟨lp.law, fun S => ?_⟩
    unfold hallCap
    refine le_inf' _ _ fun h _ => ?_
    rw [mul_sum]
    apply (transport lp.law h).mp _ S
    refine ⟨fun e b => α * x e h b, fun e b => mul_nonneg pos.le (lp.nonneg e h b), ?_, ?_, ?_⟩
    · intro e
      rw [← mul_sum, lp.total]
    · intro b
      rw [← mul_sum]
      exact lp.cap h b
    · intro e b bad
      apply mul_eq_zero_of_right
      by_cases fit : fits h b e
      · by_cases eq : h = past s r
        · subst h
          exact lp.recorded e b fun same => bad ⟨fit, fun _ => same⟩
        · exact False.elim (bad ⟨fit, fun yes => False.elim (eq yes)⟩)
      · exact lp.cover e h b fit
  rintro ⟨law, hall⟩
  have flow (h : Fin r → V) := (transport law h).mpr (fun S => by
    unfold p
    rw [← mul_sum]
    exact (hall S).trans (inf'_le _ (mem_univ h)))
  choose J nn row cap support using flow
  refine ⟨fun e h b => J h e b / α, law, fun e h b => div_nonneg (nn h e b) pos.le, ?_, ?_, ?_, ?_⟩
  · intro e h
    rw [← sum_div, row]
    exact mul_div_cancel_left₀ _ pos.ne'
  · intro e b ne
    rw [support _ e b (fun yes => ne (yes.2 rfl)), zero_div]
  · intro h b
    rw [← sum_div, show K (before [] s r) (s r) = α from rfl, mul_div_cancel₀ _ pos.ne']
    exact cap h b
  · intro e h b bad
    rw [support h e b (fun yes => bad yes.1), zero_div]

/-- Changing to the subset constraints preserves the entire set of possible objective
values, including the optimum and its attainment. -/
theorem envelopeCosts_eq_hall {T : ℕ} {K : TokenKernel V} (hK : IsRowStochastic K)
    {s : Fin T → V} (hs : Observed K s) (r : Fin T) (fits : (Fin r → V) → V → E → Prop)
    (area : E → ℝ) :
    {c | ∃ w x, EnvelopeLP K s r fits w x ∧ ∑ e, w e * area e = c} =
      {c | ∃ w, EnvelopeHall K s r fits w ∧ ∑ e, w e * area e = c} := by
  ext c
  constructor
  · rintro ⟨w, x, lp, eq⟩
    exact ⟨w, (passHall hK hs r fits w).mp ⟨x, lp⟩, eq⟩
  · rintro ⟨w, hall, eq⟩
    obtain ⟨x, lp⟩ := (passHall hK hs r fits w).mpr hall
    exact ⟨w, x, lp, eq⟩

end WhichStep.Joint
