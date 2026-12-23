module

public import WhichStep.Joint.ViewStatement

/-! # Why merged histories need a visible grade and visible successors

Two steps, tokens `0`, `1`, `2` and the record `00`. After a first token `1` or `2` the second
answer is `1` or `2`, each with probability one half. Every other answer is `0`. Only `11` and
`22` succeed. The sampler does not see whether the first token was `1` or `2`, so it gives the
same second answer after both.

Every such sampler has a successful change of the first token. The marks do not find this. They
allow the answer `2` after `1` together with the answer `1` after `2`.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

namespace ViewTies

/-- The law of the next token. -/
noncomputable def kernel : TokenKernel (Fin 3) := fun h b =>
  if h = [1] ∨ h = [2] then (if b = 0 then 0 else 1 / 2) else (if b = 0 then 1 else 0)

/-- Only the transcripts `11` and `22` succeed. -/
def success (h : List (Fin 3)) : Bool := decide (h = [1, 1] ∨ h = [2, 2])

/-- The recorded run. -/
def record : Fin 2 → Fin 3 := fun _ => 0

/-- The visible states. After one step the tokens `1` and `2` look the same. With `deep` this
stays so after the second step. -/
def merge (deep : Bool) : List (Fin 3) → List (Fin 3)
  | [a] => if a = 2 then [1] else [a]
  | [a, b] => if deep = true ∧ a = 2 then [1, b] else [a, b]
  | h => h

end ViewTies

open ViewTies in
/-- Both conditions of the theorem on partial histories are needed. There are two views. In one
the visible state determines the grade but not the next state. In the other it determines the
next state but not the grade. In both cases a change of the first step succeeds almost surely
given the record on every sampler with this view, and the mark at the root is false. No single
change works on all these samplers. With full histories the first step can fail. -/
def TieMatters : Prop :=
  IsRowStochastic kernel ∧ Observed kernel record ∧ success (List.ofFn record) = false ∧
  ¬ Sure kernel record (Within success ({0} : Finset (Fin 2)) 1) ∧
  ∀ deep : Bool, ∃ q : View kernel, q.rep = merge deep ∧
    ((∀ h : List (Fin 3), h.length = 2 → success (q.rep h) = success h) ↔ deep = false) ∧
    ((∀ (h : List (Fin 3)) a, h.length < 2 → q.rep (q.rep h ++ [a]) = q.rep (h ++ [a])) ↔
      deep = true) ∧
    q.sure record (Within success ({0} : Finset (Fin 2)) 1) ∧
    ¬ q.force record success ({0} : Finset (Fin 2)) 2 [] 1 ∧
    ∀ a : Fin 3, q.possible record fun u => success [a, u [a]] = false

end WhichStep.Joint
