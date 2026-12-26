# Lean proofs

Machine-checked proofs of the main results of "How Big Must a Planning Graph Be?", in [Lean 4](https://lean-lang.org) with its mathematics library [Mathlib](https://github.com/leanprover-community/mathlib4) (both version 4.37.1). Lean accepts a theorem only if every step of its proof is correct.

What Lean has checked are the proofs in this folder, not the text of the paper. From the draft of 25 December 2026 as revised after review, the paper's proofs of Theorems 3 and 7(b) and Proposition 14 follow the ones here. Earlier copies of that draft used volumes, integrals and a density argument instead.

Lean cannot tell whether a theorem says what the paper says. That is for a reader to check, and the table below is for that purpose. It is enough to read the definitions in `Basic.lean` and the statements of the listed theorems, not their proofs.

## What is covered

Numbers refer to the draft of 25 December 2026.

| Paper | Lean theorem | File | Notes |
|---|---|---|---|
| Definitions 1 and 6 | `Graph`, `Faithful`, `ReplanFaithful` | `Basic.lean` | Distances are written coordinate by coordinate (`Within`) |
| Theorem 2 | `upper_bound` | `Upper.lean` | Full statement |
| Theorem 3 | `lower_bound` | `Lower.lean` | Full statement |
| Proposition 4 | `one_dim_lower_bound` | `OneDim.lean` | Full statement |
| Proposition 5 | `finite_actions`, `lower_bound_restricted` | `Actions.lean` | For Theorem 3. The version for Proposition 4 is not written out |
| Theorem 7(a) | `replan_upper_bound`, `replan_sum`, `replan_sum_one` | `Upper.lean` | Full statement, for `κ < 1` and `κ = 1` |
| Theorem 7(b) | `replan_lower_bound` | `Lower.lean` | Full statement |
| Remark 9 | `replan_lower_bound_restricted` | `Actions.lean` | Full statement |
| Remark 10, first paragraph | `slow_model` | `OneDim.lean` | Full statement |
| Proposition 11 | `counting_planning`, `counting_replanning` | `Counting.lean` | **Assumes Wang's lower bound**, which appears as the hypothesis `WangBound` |
| Definition 12, Proposition 13 | `GateCorrect`, `gate_iff_faithful`, `gate_lower_bound` | `Gate.lean` | The same nodes and edges carry correct answers exactly when they carry faithful labels |
| Proposition 14 | `no_finite_graph` | `Rotation.lean` | The disc lies in the complex plane, and the rotation is multiplication by `r` with `\|r\| = 1` and no power equal to 1 |
| Proposition 16(a) | `history_graph` | `Few.lean` | The node count. The growth rate stated after it is not covered |
| Proposition 16(b) | `two_actions_lower_bound` | `Few.lean` | `n + 1` in Lean is `n'` in the paper |

## What is not covered

- **Proposition 15** (no algorithm lists the reachable places). It relies on Theorem 3 of [the planning horizons paper](../../planning-horizons).
- **Wang's theorem**, which Proposition 11 uses, and every other result that the paper cites.
- **Remark 8**, the second paragraph of **Remark 10**, the numbers in the tables, and statements about how the bounds compare or grow.
- Whether the results are new, and whether the model is a good description of real agents.

## Run it yourself

The simplest way is to look at the check named "Planning graphs" on GitHub. It runs everything below on each change to this folder.

To run it on your own computer, [install Lean](https://lean-lang.org/install/) and then, in this folder:

    lake exe cache get
    lake build

The first command downloads a ready-made Mathlib. The second checks every proof and ends with `Build completed successfully`. It also prints the axioms behind each theorem (`Audit.lean`). Only `propext`, `Classical.choice` and `Quot.sound` should appear, which are Lean's standard ones. An unfinished proof would show up as `sorryAx`.

To have the finished proofs checked again by a separate run of Lean's kernel:

    lake env leanchecker PlanningGraphs.Counting PlanningGraphs.Rotation PlanningGraphs.Gate PlanningGraphs.Actions PlanningGraphs.Few PlanningGraphs.OneDim PlanningGraphs.Upper PlanningGraphs.Lower PlanningGraphs.Basic

## Status

The Lean code was written with Claude (Anthropic). Lean has checked the proofs in this folder. No independent expert has yet compared the statements with the paper.
