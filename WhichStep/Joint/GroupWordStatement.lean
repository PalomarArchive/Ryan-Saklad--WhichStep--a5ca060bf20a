module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Fin.Tuple.Embedding
public import WhichStep.Joint.Statement
public import WhichStep.Replay.AgentWordStatement

/-! # Failed runs on finite agent tables

A failed run requires probability vectors up to the horizon, positive probability
for every recorded answer and rejection of the complete transcript.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Probability
open Replay

/-- The run `s` of an agent that is given by tables is possible and fails: all rows of the table are
probability vectors, every recorded token has a positive probability, and the transcript is no
success. -/
structure IsFailedRun (A : AgentTable) (s : Fin A.steps → Fin A.tokens) : Prop where
  rows : ∀ h, h.length < A.steps → IsProbVec (A.kernel h)
  observed : Observed A.kernel s
  failed : A.success (List.ofFn s) = false

end WhichStep.Joint
