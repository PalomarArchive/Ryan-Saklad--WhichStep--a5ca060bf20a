module

public import WhichStep.Joint.Support
public import WhichStep.Joint.ViewStatement

/-! # Exact conditional support under partial observation -/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

variable {V : Type} {T : ℕ} {K : TokenKernel V} {q : View K}

namespace View

variable [Inhabited V] {Ω : Type} {f : List V → Ω → V}

theorem read (q : View K) (w : Fin T → Ω) (h : List V) :
    response (fun k => f (q.rep k)) w h = response f w (q.rep h) := by
  by_cases lt : h.length < T
  · have lt' := (q.len h).trans_lt lt
    rw [response, dite_eq_left lt, response, dite_eq_left lt']
    rw [show (⟨(q.rep h).length, lt'⟩ : Fin T) = ⟨h.length, lt⟩ from Fin.ext (q.len h)]
  · rw [response, dite_eq_right lt, response, dite_eq_right (by rwa [q.len])]

theorem table (tied : q.restricted f) (w : Fin T → Ω) : q.respects (response f w) := by
  intro h
  rw [← read q]
  exact congrArg (fun a => response a w h) (funext tied)

variable [Fintype V]

/-- One sampler has positive posterior mass at every compatible table
obeying the prescribed ties. Read the independently sampled row at the
representative instead of independently sampling equivalent histories. -/
theorem full (q : View K) (hK : IsRowStochastic K) (T : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ q.restricted f ∧
      ∀ (s : Fin T → V) u, Legal K s u → q.respects u →
        0 < ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}
          {w | response f w = u} := by
  obtain ⟨Ω, inst, μ, f, prob, hf, positive⟩ := full_sampler hK T
  let a (h : List V) := f (q.rep h)
  have ha : IsSampler K T μ a := by
    refine ⟨fun h => hf.fibres _, ?_⟩
    intro h lt
    have law := hf.law (q.rep h) ((q.len h).trans_lt lt)
    rwa [q.law] at law
  refine ⟨Ω, inst, μ, a, prob, ha, fun h => congrArg f (q.fixed h), ?_⟩
  intro s u valid tied
  apply ProbabilityTheory.cond_pos_of_inter_ne_zero (measurableFibres_rollout a ha.fibres [] T s)
  intro null
  apply (positive s u valid).ne'
  apply ProbabilityTheory.cond_absolutelyContinuous
  apply measure_mono_null _ null
  intro w eq
  have same : response a w = u := by
    funext h
    exact (read q (f := f) w h).trans ((congrFun eq _).trans (tied h))
  exact ⟨rollout_of_legal (K := K) (by rwa [same]), same⟩

end View

theorem view_support : ViewSupport := by
  intro V _ _ T K hK q s P
  obtain ⟨Ω, inst, μ, f, prob, hf, tied, positive⟩ := q.full hK T
  constructor
  · constructor
    · intro sure u valid respect
      by_contra no
      apply (positive s u valid respect).ne'
      apply measure_mono_null _ (ae_iff.mp (sure hf tied))
      exact fun w eq => show ¬ P (response f w) by rwa [show response f w = u from eq]
    · intro all _ _ _ _ _ ha tie
      exact (ae_legal ha).mono fun w law => all _ law (View.table tie w)
  · constructor
    · rintro ⟨Ω', inst', μ', a, prob', ha, tie, pos⟩
      by_contra none
      apply pos.ne'
      apply measure_mono_null _ (ae_iff.mp (ae_legal (s := s) ha))
      exact fun w yes law => none ⟨response a w, law, View.table tie w, yes⟩
    · rintro ⟨u, valid, respect, yes⟩
      refine ⟨Ω, inst, μ, f, prob, hf, tied, (positive s u valid respect).trans_le
        (measure_mono ?_)⟩
      rintro w (eq : response f w = u)
      change P (response f w)
      rwa [eq]

end WhichStep.Joint
