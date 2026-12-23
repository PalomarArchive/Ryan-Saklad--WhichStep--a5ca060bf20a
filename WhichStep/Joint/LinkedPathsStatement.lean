module

public import WhichStep.Joint.FamilyStatement
public import WhichStep.Joint.RateStatement
public import WhichStep.Replay.LinkedNoises

/-! # A successful path when the steps may share randomness

Here the noises of the `T` steps have any joint law. The agent only has to look right, also when
tokens are overwritten: on every chain of histories, each one a beginning of the next, the natural
answers are independent and have the laws of the kernel. This is `LooksRight K 0 P f`, and such a
sampler is called *linked*. Nothing is assumed about histories that are not on one chain.

* `LinkedPaths`: the chance, given the recorded run, that some transcript answers a question about
  itself and the natural answers along it. Two backward passes give the two ends of its range, and
  every value between them occurs.
* `LinkedClear`: the least chance of blaming some member of a group, when the group can be cleared
  almost surely, and the greatest chance of a complete list.
* `LinkedBudget`, `LinkedFamily`: the same for a group with a budget and for a whole family of
  causes.
* `LinkedStates`: what the two passes have to remember for these questions.
* `LinkedMasses`, `SharedTable`: the masses in the passes are probabilities, and every random table
  that looks right is the table of a linked sampler.
* `SharedSupport`, `RowsAreNotEnough`: certain verdicts depend only on which answers are possible,
  so they are the same for linked samplers and for samplers with independent steps. The right law
  at every single history does not give the right law of a run.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Sampling (MeasurableFibres)
open Replay Structural

namespace Linked

variable {V : Type} {T : ℕ}

/-! ### The question -/

/-- The natural answers `z_u(x)` that the response table `u` gives along the transcript `x`. -/
def answers (u : List V → V) (x : Fin T → V) : Fin T → V := fun r => u (before [] x r)

/-- The event `W`: some complete transcript `x` satisfies `Q (x, z_u(x))`. The question may read
the natural answers also at the steps where `x` takes another token. -/
def SomePath (Q : (Fin T → V) → (Fin T → V) → Prop) (u : List V → V) : Prop :=
  ∃ x, Q x (answers u x)

/-- Probability of a table property given the recorded run, if the noises of the steps have the
joint law `P`. For independent noises this is `onRun`. -/
noncomputable def onLinkedRun [Inhabited V] {Ω : Type} [MeasurableSpace Ω]
    (P : Measure (Fin T → Ω)) (f : List V → Ω → V) (s : Fin T → V)
    (E : (List V → V) → Prop) : ℝ :=
  (ProbabilityTheory.cond P {w | rollout f [] T w = s}).real {w | E (response f w)}

/-- The probabilities of a table property given the recorded run, over all linked samplers. -/
def linkedValues [Inhabited V] (K : TokenKernel V) (s : Fin T → V)
    (E : (List V → V) → Prop) : Set ℝ :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin T → Ω)) (f : List V → Ω → V),
    IsProbabilityMeasure P ∧ LooksRight K 0 P f ∧ onLinkedRun P f s E = p}

/-! ### The two backward passes -/

open Classical in
/-- `m_h`: the probability of all recorded answers that are still to come at `h` and below it.
If the run begins with `h`, it is the product of the probabilities of the recorded tokens from step
`h.length` on. If not, no recorded answer is left and it is `1`. At the root it is the probability
of the run. -/
noncomputable def recordMass (K : TokenKernel V) (s : Fin T → V) (h : List V) : ℝ :=
  if h <+: List.ofFn s then ∏ j : Fin T with h.length ≤ j.val, K (before [] s j) (s j) else 1

/-- `e_h`: the least of the masses `m_{ha}` of the children of `h`. -/
noncomputable def leastChild (K : TokenKernel V) (s : Fin T → V) (h : List V) : ℝ :=
  ⨅ a, recordMass K s (h ++ [a])

/-- `A_h`: the answers at `h` that agree with the run. This is only the recorded token if the run
begins with `h`, and every token otherwise. -/
def agreeing (s : Fin T → V) (h : List V) : Set V := {b | ∀ i, h = before [] s i → b = s i}

/-- A list of `T` tokens read as a string of length `T`. -/
def string [Inhabited V] (h : List V) : Fin T → V := fun i => h.getD i default

section Passes

variable [Fintype V] [Inhabited V]

open Classical in
/-- The lower mark `ℓ(h, z)` with `n` steps left after the history `h`, where `z` lists the natural
answers at the beginnings of `h`. At a leaf it is `1` if the question is answered and `0` if not.
Before that it is the sum over `b ∈ A_h` of `K(b ∣ h) (e_h - min_a (m_{ha} - ℓ(ha, zb)))`. -/
noncomputable def lower (K : TokenKernel V) (s : Fin T → V)
    (Q : (Fin T → V) → (Fin T → V) → Prop) : ℕ → List V → List V → ℝ
  | 0, h, z => if Q (string h) (string z) then 1 else 0
  | n + 1, h, z => ∑ b with b ∈ agreeing s h, K h b *
      (leastChild K s h - ⨅ a, (recordMass K s (h ++ [a]) - lower K s Q n (h ++ [a]) (z ++ [b])))

open Classical in
/-- The upper mark `v(h, z)` with `n` steps left after the history `h`, where `z` lists the natural
answers at the beginnings of `h`. At a leaf it is `1` if the question is answered and `0` if not.
Before that it is the sum over `b ∈ A_h` of `K(b ∣ h) min(e_h, ∑_a v(ha, zb))`. -/
noncomputable def upper (K : TokenKernel V) (s : Fin T → V)
    (Q : (Fin T → V) → (Fin T → V) → Prop) : ℕ → List V → List V → ℝ
  | 0, h, z => if Q (string h) (string z) then 1 else 0
  | n + 1, h, z => ∑ b with b ∈ agreeing s h, K h b *
      min (leastChild K s h) (∑ a, upper K s Q n (h ++ [a]) (z ++ [b]))

end Passes

/-! ### Questions about blame -/

/-- The edited steps `I_u(x)` of a transcript `x` with the natural answers `z = z_u(x)`: the token
is neither the recorded one nor the natural answer. For a table `u` these are the steps with
`Edited s u x i`. -/
def edits (s x z : Fin T → V) : Set (Fin T) := {i | x i ≠ s i ∧ x i ≠ z i}

/-- The question for a group `D`: the transcript succeeds and all its edited steps lie in `D`. -/
def Repairs (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T)) (x z : Fin T → V) : Prop :=
  g (List.ofFn x) = true ∧ edits s x z ⊆ D

/-- The question for a group `D` and a budget `k`: the transcript succeeds and has at most `k`
edited steps, all of them in `D`. -/
def RepairsWithin (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T)) (k : ℕ)
    (x z : Fin T → V) : Prop :=
  g (List.ofFn x) = true ∧ edits s x z ⊆ D ∧ (edits s x z).ncard ≤ k

/-- The question for a family `F` of causes: the transcript succeeds, and its edited steps violate
the condition on `F`. They contain no requested cause under the modified definition, and no
requested cause with a single step under the other two. -/
def Violates (v : Version) (s : Fin T → V) (g : List V → Bool) (F : Family T)
    (x z : Fin T → V) : Prop :=
  g (List.ofFn x) = true ∧
    ¬ ∃ D : Finset (Fin T), F D ∧ (D : Set (Fin T)) ⊆ edits s x z ∧
      (v = .modified ∨ ∃ i, D = {i})

/-! ### Linked samplers and refinements -/

/-- A property of a refinement of the agent model and a response table. -/
abbrev Verdict (V : Type) (T : ℕ) : Type 1 :=
  ∀ {ν : Type} {W : ν → Type},
    Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W) → (List V → V) → Prop

/-- The probabilities of a verdict given the recorded run, over all linked samplers and all
refinements of the agent model. -/
def refinedValues [Inhabited V] (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (E : Verdict V T) : Set ℝ :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin T → Ω)) (f : List V → Ω → V)
      (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    IsProbabilityMeasure P ∧ LooksRight K 0 P f ∧
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ onLinkedRun P f s (E N) = p}

/-- Some linked sampler and some refinement clear the whole group: given the recorded run, almost
surely no member of `D` belongs to a cause. -/
def CanSpare [Inhabited V] (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (v : Version) (D : Finset (Fin T)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin T → Ω)) (f : List V → Ω → V)
      (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    IsProbabilityMeasure P ∧ LooksRight K 0 P f ∧
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s},
        ∀ i ∈ D, i ∉ members N v (response f w)

/-! ### The state of the two passes -/

/-- The edited steps so far, for a history `h` and the natural answers `z` at its beginnings. -/
def editsSoFar [Inhabited V] (s : Fin T → V) (h z : List V) : Set (Fin T) :=
  {i | i.val < h.length ∧ i ∈ edits s (string h) (string z)}

/-- Both marks at `h` are the same for the earlier natural answers `z` and `z'`. -/
def SameMarks [Fintype V] [Inhabited V] (K : TokenKernel V) (s : Fin T → V)
    (Q : (Fin T → V) → (Fin T → V) → Prop) (n : ℕ) (h z z' : List V) : Prop :=
  lower K s Q n h z = lower K s Q n h z' ∧ upper K s Q n h z = upper K s Q n h z'

/-- Both marks are zero. -/
def ZeroMarks [Fintype V] [Inhabited V] (K : TokenKernel V) (s : Fin T → V)
    (Q : (Fin T → V) → (Fin T → V) → Prop) (n : ℕ) (h z : List V) : Prop :=
  lower K s Q n h z = 0 ∧ upper K s Q n h z = 0

/-! ### Certain verdicts -/

section Support

variable {Ω : Type} [MeasurableSpace Ω] [Inhabited V]

/-- A sampler whose steps may share randomness. Every row gives a supported answer almost surely.
Nothing else is assumed about the laws of the rows. -/
structure SupportedSampler (K : TokenKernel V) (P : Measure (Fin T → Ω)) (f : List V → Ω → V) :
    Prop where
  prob : IsProbabilityMeasure P
  fibres : ∀ h, MeasurableFibres (f h)
  support : ∀ h : List V, h.length < T → ∀ᵐ w ∂P, 0 < K h (response f w h)

/-- All rows of the table are independent: the probability of a table is the product of the
probabilities of all its answers. -/
def IndependentRows [Fintype V] (K : TokenKernel V) (P : Measure (Fin T → Ω))
    (f : List V → Ω → V) : Prop :=
  ∀ u : List V → V, P.real {w | ∀ h : List V, h.length < T → response f w h = u h} =
    ∏ r : Fin T, ∏ h : List.Vector V r, K h.1 (u h.1)

end Support

/-- A class of samplers whose steps may share randomness. -/
abbrev SamplerClass (V : Type) (T : ℕ) : Type 1 :=
  ∀ (Ω : Type) [MeasurableSpace Ω], Measure (Fin T → Ω) → (List V → Ω → V) → Prop

/-- Given the recorded run, a property of the table is certain for every sampler of a class. -/
def SureFor [Inhabited V] (C : SamplerClass V T) (s : Fin T → V) (E : (List V → V) → Prop) :
    Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure (Fin T → Ω)) (f : List V → Ω → V), C Ω P f →
    ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s}, E (response f w)

end Linked

open Linked

/-- **A successful path under linked noises.** Take a finite alphabet, a kernel, a recorded run of
positive probability and any question `Q` about a transcript and the natural answers along it.
Over all linked samplers, the probability given the run that some transcript satisfies `Q` takes
every value from `ℓ(∅, ∅) / m_∅` to `v(∅, ∅) / m_∅`, and no other value. -/
def LinkedPaths : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ Q : (Fin T → V) → (Fin T → V) → Prop,
    linkedValues K s (SomePath Q) =
      Set.Icc (lower K s Q T [] [] / recordMass K s []) (upper K s Q T [] [] / recordMass K s [])

/-- **Clearing a group on the recorded run.** Take the lower mark for the question whether some
transcript succeeds with all its edited steps in `D`. Divided by the probability of the run it is
the least probability of blaming some member of `D`, over linked samplers and refinements, under
each of the three definitions. So the group can be cleared almost surely exactly if the mark is
zero. The greatest probability that the blamed steps are exactly the list `S` is one minus this
minimum for the complement of `S`. One linked sampler and one refinement attain the least
probability under all three definitions at once. -/
def LinkedClear : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    (∀ v : Version,
      (∀ D : Finset (Fin T),
        IsLeast (refinedValues K s g fun N u => ∃ i ∈ D, i ∈ members N v u)
          (lower K s (Repairs s g D) T [] [] / recordMass K s [])) ∧
      (∀ D : Finset (Fin T),
        CanSpare K s g v D ↔ lower K s (Repairs s g D) T [] [] = 0) ∧
      ∀ S : Finset (Fin T),
        IsGreatest (refinedValues K s g fun N u => members N v u = S)
          (1 - lower K s (Repairs s g Sᶜ) T [] [] / recordMass K s [])) ∧
    ∀ D : Finset (Fin T),
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin T → Ω)) (f : List V → Ω → V)
        (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      IsProbabilityMeasure P ∧ LooksRight K 0 P f ∧
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        ∀ v : Version, onLinkedRun P f s (fun u => ∃ i ∈ D, i ∈ members N v u) =
          lower K s (Repairs s g D) T [] [] / recordMass K s []

/-- **A group with a budget.** Over linked samplers, the probability given the run that some at most
`k` steps of `D` pass takes exactly the values between the two marks for the question with the
budget `k`, divided by the probability of the run. -/
def LinkedBudget : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ (D : Finset (Fin T)) (k : ℕ),
    linkedValues K s (Within g D k) =
      Set.Icc (lower K s (RepairsWithin s g D k) T [] [] / recordMass K s [])
        (upper K s (RepairsWithin s g D k) T [] [] / recordMass K s [])

/-- **A whole family of causes.** Take an antichain `F` of nonempty groups, which under the original
definition consists of single steps. The greatest probability, over linked samplers and
refinements, that the causes with an old step in them are exactly the groups in `F` is one minus the
lower mark for the question whether some successful transcript violates the condition on `F`,
divided by the probability of the run. -/
def LinkedFamily : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ (v : Version) (F : Family T), ProperFamily F → Eligible v F →
    IsGreatest (refinedValues K s g fun N u => HasFamily N v F u)
      (1 - lower K s (Violates v s g F) T [] [] / recordMass K s [])

/-- **What the two passes have to remember.** The marks at a history `h` depend on the earlier
natural answers `z` only through the edited steps so far. For a family their set suffices. For a
group with a budget their number suffices as long as they all lie in the group, and both marks are
zero as soon as one of them lies outside or there are more than `k`. Without a budget it suffices to
know whether they all lie in the group. -/
def LinkedStates : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ (s : Fin T → V) (g : List V → Bool) {n : ℕ} {h z z' : List V},
  h.length + n = T → z.length = h.length → z'.length = h.length →
    (∀ (v : Version) (F : Family T), editsSoFar s h z = editsSoFar s h z' →
      SameMarks K s (Violates v s g F) n h z z') ∧
    ∀ D : Finset (Fin T),
      (editsSoFar s h z ⊆ D → editsSoFar s h z' ⊆ D →
        SameMarks K s (Repairs s g D) n h z z' ∧
        ∀ k, (editsSoFar s h z).ncard = (editsSoFar s h z').ncard →
          SameMarks K s (RepairsWithin s g D k) n h z z') ∧
      (¬ editsSoFar s h z ⊆ D → ZeroMarks K s (Repairs s g D) n h z) ∧
      ∀ k, ¬ editsSoFar s h z ⊆ D ∨ k < (editsSoFar s h z).ncard →
        ZeroMarks K s (RepairsWithin s g D k) n h z

/-- **The masses are probabilities.** Under every linked sampler `m_h` is the probability that all
recorded answers at `h` and below it are given. At the root it is the probability of the run. -/
def LinkedMasses : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin T → Ω)} [IsProbabilityMeasure P]
    {f : List V → Ω → V}, LooksRight K 0 P f → ∀ s : Fin T → V,
    (∀ h, P.real {w | ∀ i, h <+: before [] s i → response f w (before [] s i) = s i} =
      recordMass K s h) ∧
    P.real {w | rollout f [] T w = s} = recordMass K s []

/-- **One random table for all steps.** Take any random response table whose answers along every
chain of histories are independent and have the laws of the kernel. Give every step a copy of the
whole table and let it read the row of its history. This is a linked sampler, and its table is the
given one. -/
def SharedTable : Prop :=
  ∀ {V : Type} [Inhabited V] {T : ℕ} {K : TokenKernel V} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : List V → Ω → V},
  (∀ h, MeasurableFibres (u h)) →
  (∀ x y : Fin T → V,
    P.real {w | ∀ r, u (before [] x r) w = y r} = ∏ r, K (before [] x r) (y r)) →
    LooksRight K 0 (P.map fun w (_ : Fin T) => w) u ∧
    ∀ (w : Ω) (h : List V), h.length < T → response u (fun _ : Fin T => w) h = u h w

/-- **Certain verdicts need only the support.** Take a class of samplers in which every row gives a
supported answer almost surely, and which contains a sampler with independent rows. A property of
the table is certain for this class exactly if it holds at every legal table. Linked samplers are
such a class. So a verdict is certain for them exactly if it is certain for the samplers with
independent steps. If the run has probability zero, all these claims hold for every property. -/
def SharedSupport : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ s : Fin T → V,
    (∀ C : SamplerClass V T,
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure (Fin T → Ω)) (f : List V → Ω → V),
        C Ω P f → SupportedSampler K P f) →
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin T → Ω)) (f : List V → Ω → V),
        C Ω P f ∧ IndependentRows K P f) →
      ∀ E : (List V → V) → Prop, SureFor C s E ↔ ∀ u, Legal K s u → E u) ∧
    ∀ E : (List V → V) → Prop,
      SureFor (fun _ _ P f => IsProbabilityMeasure P ∧ LooksRight K 0 P f) s E ↔ Sure K s E

/-- **Right rows do not make right runs.** Let two steps answer with a fair bit at every history.
Some sampler with shared randomness has the right law at every single history, and yet it never
produces the run `01`, which has probability `1 / 4`. -/
def RowsAreNotEnough : Prop :=
  ∃ (P : Measure (Fin 2 → Bool)) (f : List Bool → Bool → Bool),
    IsProbabilityMeasure P ∧ (∀ h, MeasurableFibres (f h)) ∧
    (∀ h : List Bool, h.length < 2 → ∀ a, P.real {w | response f w h = a} = 1 / 2) ∧
    P.real {w | rollout f [] 2 w = ![false, true]} = 0 ∧
    traceMass (fun _ _ => 1 / 2) [] 2 ![false, true] = 1 / 4

end WhichStep.Joint
