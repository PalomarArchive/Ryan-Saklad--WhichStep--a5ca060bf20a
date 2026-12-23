module

public import WhichStep.Joint.ListStatement

/-! # A final yes does not name one list of holds

Three steps, tokens `0`, `1`, `2` and the record `000`. After a changed first token `1` the
second step answers `1` or `2`, each with probability one half, and the third step then answers
`1`. Every other answer is `0`. Only `110` and `121` succeed.

Change the first token to `1`. If the second answer is `1`, the third step must be held at the
recorded `0`. If the second answer is `2`, the third step must run freely. So the holds depend on
the hidden answers.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

namespace CommonHolds

/-- Change step `i` to `a` and hold the steps in `H` at their recorded tokens. The other steps and
the outcome stay free. -/
def editHold {V : Type} {T : ℕ} (s : Fin T → V) (i : Fin T) (a : V) (H : Finset (Fin T)) :
    Act (Value V (T := T))
  | none => none
  | some j => if j = i then some a else if j ∈ H then some (s j) else none

/-- The law of the next token. -/
noncomputable def kernel : TokenKernel (Fin 3) := fun h b =>
  if h = [1] then (if b = 0 then 0 else 1 / 2)
  else if h = [1, 1] ∨ h = [1, 2] then (if b = 1 then 1 else 0)
  else if b = 0 then 1 else 0

/-- Only the transcripts `110` and `121` succeed. -/
def success (h : List (Fin 3)) : Bool := decide (h = [1, 1, 0] ∨ h = [1, 2, 1])

/-- The recorded run. -/
def record : Fin 3 → Fin 3 := fun _ => 0

end CommonHolds

open CommonHolds in
/-- The first step is a final yes under all three definitions. But for every new token and every
list of holds there is a compatible sampler on which this intervention fails with positive
probability given the record. -/
def NoCommonHolds : Prop :=
  IsRowStochastic kernel ∧ Observed kernel record ∧ success (List.ofFn record) = false ∧
  (∀ v : Version, Sure kernel record (Fixed v success ({0} : Finset (Fin 3)) true)) ∧
  ∀ (a : Fin 3) (H : Finset (Fin 3)), PossibleOnRun kernel record fun u =>
    ((model 3 success).solve u (editHold record 0 a H) none : Bool) = false

end WhichStep.Joint
