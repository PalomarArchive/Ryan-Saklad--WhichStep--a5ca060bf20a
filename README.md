# Which Step Broke the Agent? The proofs in Lean

This project belongs to the paper *Which Step Broke the Agent?* by Ryan Saklad. It contains the
proofs in Lean that the paper lists in its appendix on formal checks. It uses Lean 4.36.0 and
Mathlib, and no other library.

- `Challenge.lean` states the three central results, Theorem 1, Theorem 2 and
  Corollary 3. It uses Mathlib only and can be read without any other file of the project.
- `Solution.lean` repeats these definitions and statements word for word and proves them.
- `RESULTS.md` says which Lean theorem proves which result of the paper.
- `FILES.md` lists all files and says for which results each of them is needed.

## How to check the proofs

    lake exe cache get
    lake build

The first command fetches the compiled files of Mathlib. The second builds `WhichStep` and
`Solution` as well as the statement file `Challenge.lean`. The latter has three intentional
`sorry` placeholders for the Comparator challenges. No solution imports it. The build checks
the proofs in Lean. A separate Comparator run compares the three statements with the solutions.

To inspect a proof's axioms, put these lines into a new file and run `lake env lean` on it.

    import Solution
    #print axioms WhichStep.Main.every_group

All proofs in `WhichStep` and `Solution` use at most the three standard axioms of Lean,
`propext`, `Classical.choice` and `Quot.sound`.

## What the three theorems say

An agent takes `T` steps. Each step gives an answer from a finite alphabet with at least two
members. The recorded run failed. For every history the probabilities of the next answer are known.
Two things are not known. The first is how the agent turns random inputs into answers. Two agents
with the same probabilities can answer differently when a step is changed and the old random inputs
are kept. The second is which further variables a finer description of the agent has. A refinement
adds variables and keeps the effect of every intervention on the old ones.

A verdict about a group of steps is final if it is the same for every such agent, in every
refinement, almost surely given the recorded run. The verdicts are those of the three definitions of
actual cause by Halpern and Pearl. The theorems reduce final verdicts to marks that one computes
from the known probabilities, the run and the grader, backward from the complete histories.

### Theorem 1 is `one_step`

| Sentence of the paper | Part of the statement |
|---|---|
| For all three definitions, step t is a final yes exactly when the mark Force holds after some change of its answer. | The first part. `FinalYes K s g version {t}` stands on the left, for every `version`. |
| No step before the outcome is a final no. | The second part, for every `version` and every step `t`. |
| In the original model alone, the modified test gives a certain no exactly when no such changed child has the mark Can. | The third part. The model is `S.model g`, without a refinement. Certain means for every compatible sampler `S`, almost surely given the run. |
| If neither mark decides the verdict in the original model, one compatible sampler gives each answer there positive conditional probability. | The fourth part. The same sampler `S` serves both answers. |

### Theorem 2 is `every_group`

| Sentence of the paper | Part of the statement |
|---|---|
| For m = 1 the final yes test is F_D(1) in all three definitions. | The first part. The number m is `D.card`, and F_D(k) is `Budget K s g D [] k`. |
| For m ≥ 2 a group is never a final yes. | The second part, first line. |
| Its final no test is F_D(m - 1) for the modified definition, F_D(m) for the updated one, and always true for the original one. | The second part, the other three lines. |
| A proper subset must pass, or the group must pass. Passing refers to the modified test before refinement. The passing subset may vary with the hidden answers. | The third part, for every budget k. The passing subset `C` is chosen after the random inputs `w`. |
| If neither verdict is final, one compatible sampler gives each answer positive conditional probability, each in a suitable refinement. | The fourth part. There is one sampler `S`, and for each answer there is a refinement `R`. |

### Corollary 3 is `at_least_one`

| Sentence of the paper | Part of the statement |
|---|---|
| For each definition | The argument `version`. |
| some member of D is blamed in every refinement almost surely on every compatible engine | The left side. A step is blamed if it belongs to some cause `C`, which may contain new variables. |
| if and only if D is a certain group. | The right side, F_D(m) for the number m of members of D. |

## Where the statements differ from the text

- Steps are counted from zero. The history before step `t` has `t` answers.
- A compatible sampler has to give the known probabilities after histories with fewer than `T`
  answers. Longer histories never occur in a run.
- The grader is a function on all lists of answers. Only its values on lists with `T` answers matter.
- The random inputs of all steps have the same law. This is no restriction, because an input can
  consist of one part for every step.
- The random inputs, the new variables and their values are types in the lowest universe `Type`.
  A refinement may add infinitely many variables. The order in which a model is evaluated is given
  by natural numbers.
- That the recorded path has positive probability is stated step by step. Each recorded answer has
  positive probability after the history on which it was given.
- Positive conditional probability is stated as `0 < S.given s {w | ...}`. The statement does not
  say that the set is measurable. In the proof the set contains a measurable set of positive
  probability.
- Theorem 2 is stated for every group. For the empty group it holds as well, for trivial reasons.
- The third part of Theorem 2 spells out what the last column of the table in the paper says
  about the marks, for every budget and not only for the two budgets in the table.

## What is not in the project

- The paper gives the complexity arguments for Proposition 18(b), Theorem 32, Theorem 97(c),
  Theorem 101(a) and (c), Proposition 102(b), and the remarks in the appendix that proves Theorem 101.
  For example, Lean checks how to turn a graph into an agent and how a verdict about that agent
  settles the question about the graph. For long runs it checks the probability bounds for one
  test and for repeated tests. The project also counts operations in some algorithms and bounds
  the lengths of their numbers. The proofs about input encodings, Turing time and NP-completeness
  are in the paper.
- The counts from public records and the enumerations by programs are in the evidence that comes
  with the paper.

## The parts of the project

| Folder | Content |
|---|---|
| `WhichStep/Joint` | Verdicts when both the randomness and the added variables are unknown. |
| `WhichStep/Structural` | Structural models, refinements and the definitions of actual cause. |
| `WhichStep/Replay` | Samplers, replays with the old random inputs, and what reruns can tell. |
| `WhichStep/Parents` | Finding the inputs that a step uses. |
| `WhichStep/Basic` | General lemmas on finite probability, couplings and sampling rules. |

## How the proofs were made

Claude and OpenAI Codex produced most of the arguments, Lean proofs, programs and text
under the author's direction. AI systems compared the three statements in `Challenge.lean`
with the paper. Lean checks the proofs of the formal statements. Matching those statements
to the informal claims is a separate task. The author is responsible for the content.
The paper has not been peer reviewed.

The three challenges formalize results of this paper. They combine the Halpern–Pearl
definitions of actual cause with quantification over compatible sampling rules and over
refinements that preserve the interventions on the recorded variables. We know of no
independent formalization of this combined characterization and make no priority claim
about its formalization.

## Licence

Copyright 2026 Ryan Saklad. Apache License 2.0, see `LICENSE`.

The section on the generalized inverse in `WhichStep/Basic/InverseCDF.lean` adapts
[Raphael Coelho's MathFin proofs](https://github.com/formal-applied-math/formal-mathfin/blob/ed3dd859c95bd4ab2a05441e93b8c9ec731f70a7/MathFin/Probability/Laws/Quantile.lean).
Copyright (c) 2026 Raphael Coelho. All rights reserved. The original uses the same licence.
The adapted section selects the quantile and probability integral transform results,
updates imports and changes namespaces.
