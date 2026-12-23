module

public import WhichStep.Joint.MixedStatement

/-! # Finding all minimal groups by one backward pass over sets of Boolean vectors

At a fixed table, record for every group whether success is attainable when only this group may
change. This is one Boolean vector. Different tables give different vectors. A backward pass
collects the vectors of all tables whose answers lie in a given set, and both tests for the old
steps of a minimal cause can be read from them.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence

variable {V : Type} {T : ℕ}

/-- The Boolean vectors that can occur at the history `h` with `n` steps left, for tables with
answers in `A`. At a complete history every group has the grade. Before that choose one answer `a`
in `A` and one vector for each child. A group succeeds if it does after the recorded token, after
the answer `a`, or, when it contains the current step, after any token. -/
def spectra (A : List V → V → Prop) (s : Fin T → V) (g : List V → Bool) :
    ℕ → List V → Set (Finset (Fin T) → Prop)
  | 0, h => {fun _ => g h = true}
  | n + 1, h => {w | ∃ i : Fin T, h.length = i ∧ ∃ a, A h a ∧ ∃ c : V → Finset (Fin T) → Prop,
      (∀ b, c b ∈ spectra A s g n (h ++ [b])) ∧
      w = fun E => c (s i) E ∨ c a E ∨ (i ∈ E ∧ ∃ b, c b E)}

/-- **The pass finds exactly the vectors of the tables.**

* A vector is found at the empty history exactly if some table with answers in `A` has it.
* A group is minimal at a table exactly if it succeeds and fails after the removal of any one of its
  steps. So the entries for the group and for its one-step deletions suffice.
* With the answers that are possible after the record, the pass decides the test for causes made of
  steps alone. With all possible answers it decides the second condition for causes that contain an
  added variable. -/
def SpectrumTest : Prop :=
  (∀ {V : Type} [Inhabited V] {T : ℕ} (A : List V → V → Prop) (s : Fin T → V) (g : List V → Bool)
    (w : Finset (Fin T) → Prop), w ∈ spectra A s g T [] ↔
      ∃ u : List V → V, (∀ h : List V, h.length < T → A h (u h)) ∧ w = fun E => PathAt s g u E) ∧
  (∀ {V : Type} {T : ℕ} (s : Fin T → V) (g : List V → Bool) (u : List V → V)
    (D : Finset (Fin T)),
      MinimalAt s g u D ↔ PathAt s g u D ∧ ∀ i ∈ D, ¬ PathAt s g u (D.erase i)) ∧
  ∀ {V : Type} [Inhabited V] {T : ℕ} (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)),
    ((∃ u, Legal K s u ∧ MinimalAt s g u D) ↔
      ∃ w ∈ spectra (Allowed K s) s g T [], w D ∧ ∀ i ∈ D, ¬ w (D.erase i)) ∧
    ((∃ u, SupportedTable K T u ∧ MinimalAt s g u D) ↔
      ∃ w ∈ spectra (fun h a => 0 < K h a) s g T [], w D ∧ ∀ i ∈ D, ¬ w (D.erase i))

end WhichStep.Joint
