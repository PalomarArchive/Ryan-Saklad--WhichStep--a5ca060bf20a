# Which Step Broke the Agent?

[Paper on Hexagon](https://hexagonmath.org/2612.06816v1) · [Theorem statements](Challenge.lean) · [Proofs](Solution.lean) · [Result index](RESULTS.md)

An agent finishes a task and the grader rejects its answer. Suppose you have the failed
run, the grader and the probabilities of the next answer after every possible history.
Can you tell which step caused the failure?

**A backward pass through the possible histories decides which verdicts are final.**
It can also tell you that at least one step in a group must be blamed even when you
cannot name a particular step. This is the Lean 4 formalization of Ryan Saklad’s
*Which Step Broke the Agent?*

## What a final verdict means

The recorded run has positive probability. It has a fixed number of steps and uses a
finite alphabet with at least two answers. A compatible sampler realizes the known
probabilities using independent random inputs at each step. Two samplers can agree on
those probabilities and give different answers when we replay a changed history with
the original inputs.

Each variable has a natural-number rank. Its equation can read the random inputs and
variables of lower rank. A refinement may add variables. With the new variables left
free, every intervention on the old ones must reproduce their values in every context.

A group excludes the outcome. It is a cause if it passes the chosen test and no proper
subset does. A **final yes** means that for every compatible sampler and every refinement
the group is a cause almost surely given the run. A **final no** means that for each
such pair it almost surely fails to be a cause.

## Reading the results

### Theorem 1 · One step

Mark a complete history if the grader accepts it. Work backward. A history earns the
mark `Force` if holding the recorded answer leads to a marked child or **every** possible
natural answer does. The mark `Can` uses **some** in place of **every**. A natural answer
must have positive probability and agree with the record at a recorded history. An edit
can force any answer, even one with zero probability.

In `one_step`, a step is a final yes exactly when changing its answer can reach a
`Force` child. No individual step is a final no. Before refinement, the modified test
gives a certain no exactly when no changed child has the mark `Can`. When neither mark
settles that test, one compatible sampler gives both answers positive conditional probability.

### Theorem 2 · Every group

Let D contain m steps. Write F(k) for `Budget K s g D [] k`. It adds one option to
`Force`. Spend an edit to choose an answer at a step in D. Holds and natural continuations
are free. For every budget k, F(k) holds exactly when some subset of at most k steps in D
passes the modified test before refinement, almost surely for every compatible sampler.
The subset may depend on the random inputs.

For one step the final yes test is F(1). For m ≥ 2, `every_group` rules out a final yes
and gives the following criteria for a final no.

| Test | Final no exactly when |
|---|---|
| Original | Always, since every cause is a singleton |
| Updated | F(m) holds |
| Modified | F(m − 1) holds |

When neither verdict is final, one sampler gives each answer positive conditional
probability, possibly in different refinements.

### Corollary 3 · At least one of these

A step is blamed if it belongs to a minimal cause, which may include new variables.
For each test, `at_least_one` says that F(m) holds exactly when, for every compatible
sampler and refinement, D almost surely contains a blamed step given the run. Which
member is blamed may depend on the sampler, the refinement and the random inputs.

## Finite and infinite interventions

The three results use infinitary extensions of the Halpern–Pearl tests. Candidate
causes may be infinite. The original and updated tests allow infinite contingencies
and restoration holds. The updated test checks every subset of the contingency. The
modified test allows infinitely many changes and holds at actual values.

The `_finite` variants restrict all these sets to be finite, including in minimality
checks. On finite variable sets each test agrees with its infinitary version in every
context (`finite_agreement`). Even if refinements can add arbitrarily many variables,
the final verdicts and unavoidable blame are unchanged (`finite_verdicts`). Both answers
to an undecided question have witnesses adding only finitely many variables.

The distinction matters in a **fixed** refinement. In `countable_separation` the grader
always rejects. Left free, the refined outcome is true exactly when the step and all
countably many added bits are true. All default to false. An infinite contingency makes the
step a singleton cause under the original and updated tests. Under the modified test,
the step and all added bits together form an infinite minimal cause. No finite test
finds a cause here.

## Checking the proofs

The project uses Lean 4.36.0 and Mathlib. From the project directory run

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib. Its six intentional `sorry`
placeholders specify the statements selected in [comparator.json](comparator.json).
[Solution.lean](Solution.lean) proves them independently and includes `one_step_finite`,
`every_group_finite` and `at_least_one_finite`. The solutions use at most `propext`,
`Classical.choice` and `Quot.sound`. To inspect a proof, try

```lean
import Solution
#print axioms WhichStep.Main.every_group
```

[RESULTS.md](RESULTS.md) maps paper results to declarations. [FILES.md](FILES.md) lists
the modules used in each proof. [formalization.yaml](formalization.yaml) records sources,
assumptions and differences in notation.

## Scope of the formal checks

Lean numbers steps from zero. The backward pass uses exact probability supports at
histories shorter than the run and grader values on complete runs. Positive-mass claims
use outer measure. The group statement includes the empty group.
Finite refinements restrict only the number of added variables. Their value types and the
input space can be infinite.

- The paper gives the complexity arguments for Proposition 18(b), Theorem 32, Theorem 97(c),
  Theorem 101(a) and (c), Proposition 102(b), and the remarks in the appendix that proves Theorem 101.
  For example, Lean checks how to turn a graph into an agent and how a verdict about that agent
  settles the question about the graph. For long runs it checks the probability bounds for one
  test and for repeated tests. The project also counts operations in some algorithms and bounds
  the lengths of their numbers. The proofs about input encodings, Turing time and NP-completeness
  are in the paper.
- The counts from public records and the enumerations by programs are in the evidence that comes
  with the paper.

## Authorship and licence

Ryan Saklad directed the work and is responsible for its content. Claude and OpenAI Codex
produced most of the arguments, proofs, programs and text. AI systems compared the Lean statements
with the paper. The paper has not been peer reviewed.

Copyright 2026 Ryan Saklad. Apache License 2.0, see `LICENSE`.

The section on the generalized inverse in `WhichStep/Basic/InverseCDF.lean` adapts
[Raphael Coelho's MathFin proofs](https://github.com/formal-applied-math/formal-mathfin/blob/ed3dd859c95bd4ab2a05441e93b8c9ec731f70a7/MathFin/Probability/Laws/Quantile.lean).
Copyright (c) 2026 Raphael Coelho. All rights reserved. The original uses the same licence.
The adapted section selects the quantile and probability integral transform results,
updates imports and changes namespaces.
