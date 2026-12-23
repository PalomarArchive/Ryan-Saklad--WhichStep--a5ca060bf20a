module

public import WhichStep.Joint.ForwardPassStatement

/-! # The forward pass can meet exponentially many sets of histories

Two steps, `n + 3` tokens and the record `00`. After a changed first token the second answer is
`1` or `2`, each with probability one half. Every other answer is `0`. The auditor may change the
first step. There are `(n + 3) ^ 2` complete histories. But the answers after the changed first
tokens can be chosen separately, and different choices lead to different sets of reached
histories.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

namespace ManySets

open Classical in
/-- The law of the next token. -/
noncomputable def kernel (n : ℕ) : TokenKernel (Fin (n + 3)) := fun h b =>
  if ∃ a, a ≠ 0 ∧ h = [a] then (if b = 1 ∨ b = 2 then 1 / 2 else 0) else if b = 0 then 1 else 0

/-- The recorded run. -/
def record (n : ℕ) : Fin 2 → Fin (n + 3) := fun _ => 0

end ManySets

open ManySets Forward in
/-- For every set of changed first tokens there is a choice of the answer vectors with its own
last set of histories. So the forward pass meets at least `2 ^ (n + 2)` different sets, although
the sampler sees full histories and the backward pass fills only two marks for each history. -/
def ManyLayers : Prop :=
  ∀ n : ℕ, IsRowStochastic (kernel n) ∧ Observed (kernel n) (record n) ∧
    ∃ q : View (kernel n), (∀ h, q.rep h = h) ∧
      ∃ last : Finset (Fin (n + 2)) → Set (List (Fin (n + 3)) × ℕ), Function.Injective last ∧
        ∀ S, ∃ a, Vectors q (record n) a ∧
          last S = layer (record n) ({0} : Finset (Fin 2)) 1 a 2

end WhichStep.Joint
