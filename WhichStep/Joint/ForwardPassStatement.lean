module

public import WhichStep.Joint.ViewStatement

/-! # An exact forward pass for every view of the histories

The auditor's calculation goes forward. It keeps all histories that can be reached, each with the
largest number of edits that can be left there. At each depth it reads one vector of answers. For
the certain test it has to end in a success for every choice of the vectors, for the possible
test for some choice.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

variable {V : Type} {T : ℕ}

namespace Forward

/-- One step of the pass, before step `i` with the vector of answers `a`. Each history in `R` is
continued with the recorded token, with its answer, and with every token at the price of one
edit if the group contains `i`. -/
def expand (s : Fin T → V) (C : Finset (Fin T)) (i : Fin T) (a : List V → V)
    (R : Set (List V × ℕ)) : Set (List V × ℕ) :=
  {p | ∃ h j b, (h, j) ∈ R ∧ ((p = (h ++ [b], j) ∧ (b = s i ∨ b = a h)) ∨
    (p = (h ++ [b], j - 1) ∧ i ∈ C ∧ 0 < j))}

/-- Discard all budgets of a history except the largest one. -/
def largest (R : Set (List V × ℕ)) : Set (List V × ℕ) :=
  {p | p ∈ R ∧ ∀ j, (p.1, j) ∈ R → j ≤ p.2}

/-- The histories kept after `n` steps, each with a budget. The vector `a n` gives the answers at
the histories of length `n`. -/
def layer (s : Fin T → V) (C : Finset (Fin T)) (k : ℕ) (a : ℕ → List V → V) :
    ℕ → Set (List V × ℕ)
  | 0 => {([], k)}
  | n + 1 => if lt : n < T then largest (expand s C ⟨n, lt⟩ (a n) (layer s C k a n)) else ∅

/-- The pass ends with a success. -/
def Accepts (s : Fin T → V) (g : List V → Bool) (C : Finset (Fin T)) (k : ℕ)
    (a : ℕ → List V → V) : Prop :=
  ∃ p ∈ layer s C k a T, g p.1 = true

/-- At each depth one permitted answer for every visible state. -/
def Vectors {K : TokenKernel V} (q : View K) (s : Fin T → V) (a : ℕ → List V → V) : Prop :=
  ∀ n < T, ∀ h : List V, h.length = n → q.permitted s h (a n h) ∧ a n (q.rep h) = a n h

end Forward

open Forward

/-- At one table that fits the record, the pass ends with a success exactly if at most `k` steps
of the group pass together. -/
def ForwardTable : Prop :=
  ∀ {V : Type} [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {u : List V → V},
  Legal K s u → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ (C : Finset (Fin T)) (k : ℕ), Accepts s g C k (fun _ => u) ↔ Within g C k u

/-- The exact test for an arbitrary view. Nothing is assumed about the grade and the next visible
state. The group passes with `k` edits almost surely given the record on every sampler with this
view exactly if the pass succeeds for every choice of the answer vectors. It passes with positive
probability on some sampler with this view exactly if the pass succeeds for some choice. -/
def ForwardPass : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ (q : View K) (C : Finset (Fin T)) (k : ℕ),
    (q.sure s (Within g C k) ↔ ∀ a, Vectors q s a → Accepts s g C k a) ∧
    (q.possible s (Within g C k) ↔ ∃ a, Vectors q s a ∧ Accepts s g C k a)

end WhichStep.Joint
