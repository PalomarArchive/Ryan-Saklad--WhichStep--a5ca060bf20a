module

public import WhichStep.Joint.NessRateStatement

/-! # Contexts that carry more than the response table

The other statements take the response table as the context of the structural model. A context
can also be the complete random input of the run, or a table together with an independent coin.
The map `π` below gives the table of each context. Final verdicts and possible lists do not
change. With one more coin the attainable probabilities fill an interval.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay Structural

/-- The same model with other contexts. The map gives the old context of each new one. -/
def pull {U U' ι : Type} {V : ι → Type} (π : U' → U) (M : Model U ι V) : Model U' ι V where
  rank := M.rank
  eqn c := M.eqn (π c)

/-- The old steps that occur in some cause of the outcome at the context `c`. -/
noncomputable def listAt {V Γ : Type} {T : ℕ} {ν : Type} {W : ν → Type}
    (N : Model Γ (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)) (v : Version) (c : Γ) :
    Finset (Fin T) := by
  classical
  exact Finset.univ.filter fun i => v.Blames N c (.inl (some i)) (.inl none)

/-- A verdict on a group is final at a context exactly if it is final at its response table over
refinements whose contexts are the tables. If the contexts are the random inputs of a sampler,
take `π = response f`. The group may be empty. -/
def AnyContexts : Prop :=
  ∀ {V : Type} [Nontrivial V] {T : ℕ} (g : List V → Bool) {Γ : Type} (π : Γ → List V → V)
    (v : Version) (C : Finset (Fin T)) (b : Bool) (c : Γ),
    (∀ (ν : Type) (W : ν → Type)
        (N : Model Γ (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (pull π (model T g)) →
        (v.Cause N c (old (group C)) (.inl none) ↔ b = true)) ↔ Fixed v g C b (π c)

/-- The lists of blamed steps that occur at a context are those whose other steps do not pass at
its response table. One refinement gives any choice of such lists, one for each context, under
all three definitions and with each listed step a cause on its own. -/
def ListsAtContexts : Prop :=
  ∀ {V : Type} [Nontrivial V] {T : ℕ} (g : List V → Bool) {Γ : Type} (π : Γ → List V → V),
    (∀ {ν : Type} {W : ν → Type}
      (N : Model Γ (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (pull π (model T g)) →
        ∀ (v : Version) (c : Γ), ¬ Pass g (listAt N v c)ᶜ (π c)) ∧
    ∀ S : Γ → Finset (Fin T), (∀ c, ¬ Pass g (S c)ᶜ (π c)) →
      ∃ (ν : Type) (W : ν → Type) (N : Model Γ (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (pull π (model T g)) ∧
        ∀ (v : Version) (c : Γ), listAt N v c = S c ∧
          ∀ i ∈ S c, v.Cause N c (fun k => k = .inl (some i)) (.inl none)

/-- The probability, given the run, of a property of the response table and of one more coin
that is independent of the run and of the table and has the law `θ`. -/
noncomputable def onRunWithCoin {V : Type} [Inhabited V] {T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : List V → Ω → V) (s : Fin T → V) (θ : Measure Bool)
    (P : (List V → V) × Bool → Prop) : ℝ :=
  ((ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}).prod θ).real
    {p | P (response f p.1, p.2)}

/-- Let the context be the response table together with one independent coin. Then the attainable
probabilities of a yes to a question about the list fill the whole interval between the two
extreme events, if the coin may have any bias. The refinement can be the same for all three
definitions, with each listed step a cause on its own. -/
def CoinRates : Prop :=
  ∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ} (g : List V → Bool) (s : Fin T → V)
    (Q : (List V → V) → Finset (Fin T) → Prop) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : TokenKernel V} {f : List V → Ω → V}, IsSampler K T μ f →
    let I := Set.Icc (onRun μ f s fun u => ∀ S : Finset (Fin T), ¬ Pass g Sᶜ u → Q u S)
      (onRun μ f s fun u => ∃ S : Finset (Fin T), ¬ Pass g Sᶜ u ∧ Q u S)
    (∀ (θ : Measure Bool) [IsProbabilityMeasure θ] {ν : Type} {W : ν → Type}
      (N : Model ((List V → V) × Bool) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (pull Prod.fst (model T g)) →
      ∀ v, onRunWithCoin μ f s θ (fun c => Q c.1 (listAt N v c)) ∈ I) ∧
    ∀ p ∈ I, ∃ (θ : Measure Bool) (_ : IsProbabilityMeasure θ) (ν : Type) (W : ν → Type)
      (N : Model ((List V → V) × Bool) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (pull Prod.fst (model T g)) ∧
      ∀ v, onRunWithCoin μ f s θ (fun c => Q c.1 (listAt N v c)) = p ∧
        ∀ c, ∀ i ∈ listAt N v c, v.Cause N c (fun k => k = .inl (some i)) (.inl none)

end WhichStep.Joint
