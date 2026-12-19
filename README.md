# NonfreeCompactProjective

A Lean 4 formalization of *A Nonfree Compact Projective Condensed Abelian Group — A construction with trees and
Boolean algebras*. Its main result, Theorem 10.18, answers Question 3.6 of Clausen and Scholze, *Condensed
Mathematics and Complex Geometry* (arXiv:2605.11731):

> There exists a nonzero compact projective condensed abelian group that is not isomorphic to the free condensed
> abelian group Z[X] on any extremally disconnected compact Hausdorff space X.

Lean's comparator accepts this library against [`Challenge.lean`](Challenge.lean), a 12-line statement of
Theorem 10.18 that uses only Mathlib: the library proves exactly that statement, Lean's kernel accepts the
proof, and the proof uses no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The library has
no `sorry`.

## Targets

The library proves the thirteen results below and a new version of **Theorem 10.18** in
Mathlib's `CondensedAb`. [`Challenge.lean`](Challenge.lean) contains only `import Mathlib`,
the necessary opens and universe, and the single obligation
`Paper.exists_nonfree_compact_projective_condensed`, with one `sorry`. It has **12 lines**
and **no supporting declarations**: the statement uses only Mathlib's `CondensedAb`,
`Condensed.freeAb`, `Stonean`, `IsZero`, `IsFinitelyPresentable.{u+1}`, and `Projective`.

The proof is in [`Paper/Condensed/NonfreeCompactProjective.lean`](Paper/Condensed/NonfreeCompactProjective.lean).
The original thirteen targets and `Paper.exists_nonfree_compact_projective_global` remain proved.
The former central module `Paper/Theorem1018Definitions.lean` is removed; its declarations are back
in their original modules.

| Result | Lean declaration | Module |
|---|---|---|
| Proposition 3.29 | `Paper.Tree.conditional_exclusion` | `Targets.ConditionalExclusion` |
| Theorem 4.12 | `Paper.tree_family` | `Targets.TreeFamily` |
| Lemma 4.19 | `Paper.adjoin_fixed_external_parameters` | `Targets.ExternalParameters` |
| Lemma 4.20 | `Paper.three_similar_successors` | `Targets.ThreeSimilarSuccessors` |
| Proposition 5.1 | `Paper.no_embedding_of_ordinaryRepresentation` | `Targets.TreeAlgebraExclusion` |
| Proposition 7.14 | `Paper.exists_ordinary_tree_stage_codes` | `Targets.StageCodes` |
| Proposition 7.21 | `Paper.treeAlgebra_not_embeddable_complementary_interval_of_sourceCompatible` | `Targets.ComplementaryIntervalOmission` |
| Theorem 8.2 | `Paper.exists_booleanRetractionObstruction` | `Targets.BooleanRetractionObstruction` |
| Lemma 10.11 | `Paper.finiteBranchRepresentations` | `Targets.FiniteBranchRepresentations` |
| Theorem 10.14 | `Paper.topologicalCriterion` | `Targets.TopologicalCriterion` |
| Proposition 10.16 | `Paper.boundedSite_comparison_sameFunctor` | `Targets.PassageToLargerSite` |
| Proposition 10.17 | `Paper.exists_retractClopenObstruction` | `Targets.RetractionOfSpaces` |
| **Theorem 10.18** | **`Paper.exists_nonfree_compact_projective`** | **`Targets.NonfreeCompactProjective`** |

[`GOAL.md`](GOAL.md) states each target in one line and gives the scope.

## Checking the result

Lean 4.35.0 and Mathlib v4.35.0, pinned in `lean-toolchain` and `lake-manifest.json`. Lean 4.35.0 includes
the comparator as `lake comparator`. It needs Linux with [bubblewrap](https://github.com/containers/bubblewrap)
(`bwrap`) installed, and builds and checks the project inside that sandbox. From the repository root:

```bash
lake exe cache get   # Mathlib's compiled files (optional, if you trust Mathlib's cache)
lake comparator      # reads comparator.json; builds the project and checks it
```

A successful check ends with

```text
Lean default kernel accepts the solution
Your solution is okay!
```

and exit code 0. With Mathlib's cache this takes a few minutes. `lake comparator --paranoid` also runs the
other kernel checkers bundled with Lean: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`
and `con-ron`.

[`comparator.json`](comparator.json) takes `Challenge` as the challenge and `TargetsCheck` as the solution.
It names the one theorem `Paper.exists_nonfree_compact_projective_condensed`, declares no definitions to be
filled in, and permits only the three axioms above. `TargetsCheck` imports the library, the thirteen original
targets and the Mathlib proof. To build the library without the comparator, run `lake build`.

The standalone Challenge has 12 lines. Compactness uses `u+1`, the native hom universe of
`CondensedAb.{u}`, which has all colimits of that size. The proof covers every small filtered
diagram in that universe.

## Verification

- [Lean comparator](https://github.com/leanprover/comparator) accepts `TargetsCheck` against the
  Mathlib-only Challenge for `Paper.exists_nonfree_compact_projective_condensed`. The configuration
  has no definition holes and permits only `propext`, `Classical.choice`, and `Quot.sound`.
  Full `lake build` passes, and `#print axioms` confirms precisely these three axioms for the new
  theorem and all original targets. The Lean 4.35.0 comparator uses the real Landrun sandbox.
  See [`verification/theorem-10.18-comparator.md`](verification/theorem-10.18-comparator.md).
- On 2026-12-19 the comparator built into Lean 4.35.0 (`lake comparator`, with the bubblewrap sandbox)
  accepted the same configuration from a fresh clone: `Lean default kernel accepts the solution`, exit code 0.
- Both ambient formulations are proved: the paper's global category assembled from bounded sites,
  and Mathlib's coherent sheaves on all `CompHaus.{u}`. The new comparison carries bounded free
  objects and their split kernels to the corresponding Mathlib objects. Both witnesses come from
  the same retraction with the clopen obstruction; the new proof establishes compactness and
  projectivity directly in Mathlib's ambient category. This does not require an equivalence of the
  entire ambient categories.
- The earlier, thirteen-target archive was accepted by comparator and replayed in six kernel checks, with
  96 accepting runs in all. That historical run disabled the sandbox with human approval. Its reports,
  [`verification/final-verification.md`](verification/final-verification.md) and
  [`verification/completion.md`](verification/completion.md), describe the earlier Challenge and refer to
  machine-local run directories outside this repository.
- All thirteen library statements, read with their definitions, were reviewed against the paper by a worker
  that did not write them: [`reviews/`](reviews), each ending with `Verdict: locked`.

## How it was made

The formalization was produced by [SHEAF](https://github.com/frenzymath/SHEAF), with Codex agents (gpt-6.1-sol,
reasoning xhigh): one main agent and workers dispatched by code, with the three stages run in parallel. The DAG of
statements it worked on is in [`dag/nodes/`](dag/nodes).

From the first message to the main agent to the moment the last proof was accepted and the whole library compiled:

| | |
|---|---|
| Elapsed | 5 h 48 min (2026-11-15 19:16:39 to 2026-11-16 01:04:37, UTC+8) |
| Worker runs | 587 |
| API responses | 17,090 |
| Input tokens | 1,803.6 M, of which 1,707.8 M cached |
| Output tokens | 11.3 M, of which 4.5 M reasoning |

The human set the targets and settings at the start and answered three questions about the final verification at
the end. The final verification, which followed, is not counted above.

## Layout

| Path | Content |
|---|---|
| `Paper/`, `Paper.lean` | the library |
| `Targets/` | one module per original target |
| `Paper/Condensed/` | comparison with Mathlib and the new Theorem 10.18 proof |
| `Challenge.lean` | only the Mathlib Theorem 10.18 obligation, with one `sorry` |
| `TargetsCheck.lean` | imports all original targets and the Mathlib condensed proof |
| `dag/nodes/` | the DAG: one node per statement, with its natural-language proof and dependencies |
| `reviews/` | the reviews of the target statements |
| `verification/` | the current comparator run and historical archive verification records |

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
