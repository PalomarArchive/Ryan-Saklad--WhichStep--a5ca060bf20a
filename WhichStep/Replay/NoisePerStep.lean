module

public import WhichStep.Replay.OneRunRemarksStatement

/-! # Steps that read noises of different kinds

`IsSampler` gives every step a noise from the same space and with the same law. An agent can use
different kinds of noise, for example a uniform number for a token and the state of a tool for its
answer. This is no loss. Give every step a copy of the noises of all steps, and let it read only
its own. The result is a sampler in the sense of `IsSampler`, and it has the same runs, the same
replays and the same blames (`oneNoiseLawIsEnough`).

The proof reads the own noise of every step from its copy. This map takes the law of the copies to
the law of the noises (`measurePreserving_ownNoise`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Decision (integral_comp_eq_sum_fibres)
open Basic.Sampling (IsCalibrated MeasurableFibres)
open Basic.Sequence (TokenKernel before rollout rollout_apply rollout_eq_iff tapeLaw)

universe u v w

/-- Two step functions that answer alike at every step of every path produce the same run, also if
they read noises from different spaces. -/
theorem rollout_eq_of_steps {V : Type u} {U : Type v} {U' : Type w} {s : List V → U → V}
    {s' : List V → U' → V} (h : List V) {n : ℕ} {u : Fin n → U} {u' : Fin n → U'}
    (agree : ∀ (x : Fin n → V) i, s (before h x i) (u i) = s' (before h x i) (u' i)) :
    rollout s h n u = rollout s' h n u' :=
  (rollout_eq_iff s h n u _).mpr fun i => by
    rw [agree]
    exact (rollout_apply s' h n u' i).symm

/-- A measure-preserving map takes the law given the preimage of an event to the law given the
event. -/
theorem measurePreserving_cond {Ω : Type v} {Ω' : Type w} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {D : Ω → Ω'}
    (hD : MeasurePreserving D P P') {S : Set Ω'} (hS : MeasurableSet S) :
    MeasurePreserving D (ProbabilityTheory.cond P (D ⁻¹' S)) (ProbabilityTheory.cond P' S) := by
  refine ⟨hD.measurable, ?_⟩
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul,
    (hD.restrict_preimage hS).map_eq, hD.measure_preimage hS.nullMeasurableSet]
  exact hD.measurable.aemeasurable

section OwnNoise

variable {V : Type u} {T : ℕ} {Ω : Fin T → Type v} [∀ r, MeasurableSpace (Ω r)]

/-- Every step has a copy of all noises. Step `r` reads the noise of step `r` in its copy. -/
def ownNoise (w : Fin T → ∀ r, Ω r) : ∀ r, Ω r := fun r => w r r

/-- If the copies are independent, the noises that the steps read are independent, and each has its
own law. -/
theorem measurePreserving_ownNoise (ν : ∀ r, Measure (Ω r)) [∀ r, IsProbabilityMeasure (ν r)] :
    MeasurePreserving ownNoise (tapeLaw (Measure.pi ν) T) (Measure.pi ν) :=
  measurePreserving_pi (fun _ => Measure.pi ν) ν fun r => measurePreserving_eval ν r

variable [Nonempty V]

/-- The agent as a sampler with one kind of noise. The answer to a history of length `r` reads the
noise of step `r` in a copy of all noises. -/
noncomputable def withCopies (F : (r : Fin T) → List V → Ω r → V) (h : List V) (u : ∀ r, Ω r) : V :=
  if hr : h.length < T then F ⟨h.length, hr⟩ h (u ⟨h.length, hr⟩) else Classical.arbitrary V

omit [∀ r, MeasurableSpace (Ω r)] in
private theorem withCopies_step (F : (r : Fin T) → List V → Ω r → V) {h : List V} {r : Fin T}
    (hr : h.length = r) (u : ∀ r, Ω r) : withCopies F h u = F r h (u r) := by
  obtain ⟨r, lt⟩ := r
  subst hr
  exact dite_eq_left lt

variable [Fintype V] {K : TokenKernel V} {ν : ∀ r, Measure (Ω r)}
  [∀ r, IsProbabilityMeasure (ν r)] {F : (r : Fin T) → List V → Ω r → V}

omit [Fintype V] in
/-- The agent with copies of all noises is a sampler for its kernel. -/
theorem isSampler_withCopies (fibres : ∀ r h, MeasurableFibres (F r h))
    (law : ∀ (r : Fin T) (h : List V), h.length = r → IsCalibrated (ν r) (F r h) (K h)) :
    IsSampler K T (Measure.pi ν) (withCopies F) where
  fibres h := by
    by_cases hr : h.length < T
    · intro a
      have eq : {u | withCopies F h u = a} =
          Function.eval ⟨h.length, hr⟩ ⁻¹' {z | F ⟨h.length, hr⟩ h z = a} := by
        ext u
        exact Eq.congr_left (withCopies_step F (r := ⟨h.length, hr⟩) rfl u)
      rw [eq]
      exact measurable_pi_apply _ (fibres _ h a)
    · intro a
      have eq : {u | withCopies F h u = a} = {_u | Classical.arbitrary V = a} := by
        ext u
        exact Eq.congr_left (dite_eq_right hr)
      rw [eq]
      exact MeasurableSet.const _
  law h hr := by
    have own := (law ⟨h.length, hr⟩ h rfl).comp_measurePreserving
      (measurePreserving_eval ν ⟨h.length, hr⟩) (fibres _ h)
    have eq : withCopies F h =
        F ⟨h.length, hr⟩ h ∘ Function.eval (⟨h.length, hr⟩ : Fin T) :=
      funext fun u => withCopies_step F (r := ⟨h.length, hr⟩) rfl u
    rwa [eq]

end OwnNoise

/-- **One law for the noises is enough.** Let step `r` read a noise of the law `ν r` from its own
space `Ω r`, let the noises of different steps be independent, and let `F r h` be the answer of
step `r` to the history `h`. Give every step a copy of all noises, of which it reads its own. This
is a sampler in the sense of `IsSampler`, and it has the same blames as the agent. -/
theorem oneNoiseLawIsEnough : OneNoiseLawIsEnough.{u, v} := by
  intro V _ _ K T Ω _ ν _ F fibres law
  have sampler := isSampler_withCopies (K := K) (ν := ν) fibres law
  refine ⟨withCopies F, sampler, fun g s t a => ?_⟩
  let steps (h : List V) (z : (r : Fin T) × Ω r) : V := F z.1 h z.2
  have len (x : Fin T → V) (i : Fin T) : (before [] x i).length = i := by simp [before]
  have runs (w : Fin T → ∀ r, Ω r) :
      rollout (withCopies F) [] T w = rollout steps [] T fun r => ⟨r, ownNoise w r⟩ :=
    rollout_eq_of_steps [] fun x i => withCopies_step F (len x i) _
  have replays (w : Fin T → ∀ r, Ω r) : rollout (changed (withCopies F) t a) [] T w =
      rollout (changed steps t a) [] T fun r => ⟨r, ownNoise w r⟩ :=
    rollout_eq_of_steps [] fun x i => by
      simp only [changed]
      rw [withCopies_step F (len x i)]
      rfl
  have onPaths (r : List V → (r : Fin T) × Ω r → V)
      (hr : ∀ h i, MeasurableFibres fun z => r h ⟨i, z⟩) :
      MeasurableFibres fun u : ∀ r, Ω r => rollout r [] T fun i => ⟨i, u i⟩ := by
    intro x
    have eq : {u : ∀ r, Ω r | rollout r [] T (fun i => ⟨i, u i⟩) = x} =
        Set.univ.pi fun i => {z | r (before [] x i) ⟨i, z⟩ = x i} := by
      ext u
      simp [rollout_eq_iff]
    rw [eq]
    exact MeasurableSet.univ_pi fun i => hr _ i _
  have replayFibres := onPaths (changed steps t a) fun h i b => by
    by_cases ht : h.length = t
    · have eq : {z | changed steps t a h ⟨i, z⟩ = b} = {_z | a = b} := by ext z; simp [changed, ht]
      rw [eq]
      exact MeasurableSet.const _
    · have eq : {z | changed steps t a h ⟨i, z⟩ = b} = {z | F i h z = b} := by
        ext z; simp [changed, ht, steps]
      rw [eq]
      exact fibres i h b
  have event : MeasurableSet {u : ∀ r, Ω r | rollout steps [] T (fun r => ⟨r, u r⟩) = s} :=
    onPaths steps (fun h i => fibres i h) s
  have own := measurePreserving_cond (measurePreserving_ownNoise ν) event
  have given : {w | rollout (withCopies F) [] T w = s} =
      ownNoise ⁻¹' {u : ∀ r, Ω r | rollout steps [] T (fun r => ⟨r, u r⟩) = s} := by
    ext w
    exact Eq.congr_left (runs w)
  rw [blame, given]
  simp only [replays]
  refine (integral_comp_eq_sum_fibres (fun x => own.measurable (replayFibres x))
    fun x => g (List.ofFn x)).trans (Eq.trans ?_
      (integral_comp_eq_sum_fibres replayFibres fun x => g (List.ofFn x)).symm)
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [← own.map_eq, map_measureReal_apply own.measurable (replayFibres x)]
  rfl

end WhichStep.Replay
