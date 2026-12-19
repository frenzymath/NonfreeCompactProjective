# GOAL

The human approved all 13 targets and the scope on 2026-11-15.

Formalize the following results of *A Nonfree Compact Projective Condensed Abelian Group — A construction with trees and Boolean algebras*, supplied as `literature/nonfree_tree_algebra_lecture.pdf`, with no `sorry` in the library.

| Label in the paper | Statement in one line | Lean declaration | Module |
|---|---|---|---|
| Proposition 3.29 | The three-similar-pairs property for code assignments excludes embeddings of the source tree algebra into an ordinarily represented algebra with finite codes on a dense subalgebra. | `Paper.Tree.conditional_exclusion` | `Targets.ConditionalExclusion` |
| Theorem 4.12 | The constructed tree family supplies a branch and increasing ordinal bounds whose three restriction tuples have matching lengths and types over exhausting cuts. | `Paper.tree_family` | `Targets.TreeFamily` |
| Lemma 4.19 | Along the cuts of Theorem 4.12, sufficiently late tuple-type comparisons remain valid after adjoining any fixed finite list of external parameters. | `Paper.adjoin_fixed_external_parameters` | `Targets.ExternalParameters` |
| Lemma 4.20 | Every code assignment on the source tree, finite on branches, has a branch and level giving three similar code pairs over the other trees. | `Paper.three_similar_successors` | `Targets.ThreeSimilarSuccessors` |
| Proposition 5.1 | An ordinary representation over the other trees, finite on a dense subalgebra, excludes an embedding of the omitted tree algebra. | `Paper.no_embedding_of_ordinaryRepresentation` | `Targets.TreeAlgebraExclusion` |
| Proposition 7.14 | Stage codes give an ordinary representation of an insertion chain's dense algebra, including the stated initial-segment and restarted-chain variants. | `Paper.exists_ordinary_tree_stage_codes` | `Targets.StageCodes` |
| Proposition 7.21 | The tree algebra assigned to an insertion stage does not embed into the final complete algebra's interval complementary to that stage's insertion element. | `Paper.treeAlgebra_not_embeddable_complementary_interval_of_sourceCompatible` | `Targets.ComplementaryIntervalOmission` |
| Theorem 8.2 | There are nontrivial complete ccc Boolean algebras D ⊆ B and a retraction p : B → D with order-dense kernel, such that D below any positive d cannot embed into B below any positive kernel element b. | `Paper.exists_booleanRetractionObstruction` | `Targets.BooleanRetractionObstruction` |
| Lemma 10.11 | The free condensed abelian group on Y evaluates at a point as the ordinary free abelian group on Y; maps out of a free object on an extremally disconnected X have finite branch representations with the stated pointwise formula. | `Paper.finiteBranchRepresentations` | `Targets.FiniteBranchRepresentations` |
| Theorem 10.14 | A retraction of nonempty extremally disconnected compact Hausdorff spaces satisfying the density and clopen obstruction conditions has a nonzero compact projective split kernel that is not free at that size bound. | `Paper.topologicalCriterion` | `Targets.TopologicalCriterion` |
| Proposition 10.16 | Restriction from a larger test site has a fully faithful left adjoint preserving colimits, free objects on smaller spaces, and kernels of split epimorphisms. | `Paper.boundedSite_comparison_sameFunctor` | `Targets.PassageToLargerSite` |
| Proposition 10.17 | There exist nonempty extremally disconnected compact Hausdorff spaces with a retraction satisfying both density and clopen obstruction conditions. | `Paper.exists_retractClopenObstruction` | `Targets.RetractionOfSpaces` |
| Theorem 10.18 | There exists a nonzero compact projective condensed abelian group not isomorphic to the free condensed abelian group on any extremally disconnected compact Hausdorff space. | `Paper.exists_nonfree_compact_projective` | `Targets.NonfreeCompactProjective` |

Out of scope: pedagogical examples and independent generalizations are not separate targets. Foundational results needed by any listed target remain in scope. No mathematical part of the construction or of the global size-bound conclusion is omitted.

Completion criterion, both parts:

1. [Lean comparator](https://github.com/leanprover/comparator) accepts the library against `lean/Challenge.lean`: every target is proved with exactly the statement written there, with no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
2. Every statement in `lean/Challenge.lean`, read with the definitions it uses, means exactly what the statement in the paper means, as the review in `coord/targets-review/` shows.

The human explicitly approved the final verification trust boundary on 2026-11-15T17:18:13.026573+00:00: use attested trusted exports with sandbox disablement and its warning retained. Comparator, the exact standard-three-axiom policy, every retained proof and all six external kernel checks remain required; the local export/checker processes and their attested inputs are trusted. This route does not claim adversarial-code isolation. Decision evidence: `coord/decisions/1794762663-human-approvals.json`; policy: `coord/verification-policy.json`.
