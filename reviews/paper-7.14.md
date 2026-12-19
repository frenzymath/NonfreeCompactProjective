# Review of Proposition 7.14

Task: `review-paper-7.14`, stage 2, group `w020`.
Reviewed binding: DAG node `paper-7.14`, declaration
`Paper.exists_ordinary_tree_stage_codes`, module `Targets.StageCodes`.
Current semantic statement fingerprint: `49a6c9265f101da9`.
The reviewer did not write this declaration. This delivery replaces only the
review; it changes no Lean statement, definition, proof, or DAG node.

The current statement matches Proposition 7.14 and its Definition 7.11
context. It identifies the actual tree factors and generators, computes the
literal marker/tagging/inclusion maps, and existentially supplies a finite
stage-code assignment together with its ordinary property. Arbitrary interval
bounds include the initial-segment and restarted-chain variants. The verdict
is **locked**. This is a semantic statement review, not certification that the
remaining postponed helper proofs have been completed.

## Source, verbatim statement, and scope

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Section 7.4,
Proposition 7.14, printed page **52**, which is also PDF page 52. Its context
and code construction are on printed pages 49–50. The following transcription
was checked directly with `pdftotext -f 52 -l 52 -layout`; only line wrapping
has been normalized:

> Proposition 7.14 (The stage codes are ordinary). An insertion chain with an initial ordinary representation by finite codes has an ordinary representation of its dense algebra by the stage codes of Definition 7.11. This applies also to an initial segment of the chain and to a chain started at ζ with the stated base representation.

Section 7.4 starts on page 49 with:

> Here we use the tree factors Eα = BA(Iα), with the generators xη from Definition 3.10.

Definition 7.11 assumes an ordinary finite-code representation of `Aζ` over a
tagged sum whose indices are below `ζ`, enlarges that sum to contain the
subsequent nonzero insertion summands, wraps initial codes in `Base`, and
chooses one finite expression for each genuinely new successor element. Its
marker is the literal node `tα = (λ·α)`, and generator arguments are the literal
shifted nodes `η♯`. Old codes are retained at successors, zero insertions, and
limits. The definition explicitly says: “This gives the assignment a↦→ code(a).”

Definition 4.11, pages 26–27, translates only the first coordinate by
`a ↦ λ·ξ + a`, translates all entries if that coordinate is a triple, and
identifies all roots. The shift preserves and reflects the tree tests on an
individual summand. Length-one markers recover stage order by the sibling
test. The trees `Iα` are the stationary-supremum trees of Definition 4.10;
their fixed cardinal is the `λ = (2^(2^ℵ₀))⁺` fixed after Definition 4.4.

## Current Lean statement

This is the complete statement in the reviewed source, omitting only its
proof body:

```lean
theorem exists_ordinary_tree_stage_codes {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (ζ δ : InsertionChainIndex F) (hζδ : ζ ≤ δ)
    (H₀ : Set (Ordinal.{u})) (hH₀ : H₀ ⊆ D.priorTags ζ)
    (A : CodeAlphabet.{v})
    (initialCode : (C.stage ζ).dense →
      FiniteCode A (stationaryTaggedSum H₀ (hH₀.trans (D.priorTags_subset ζ))).Node)
    (hinitial : CodeRepresentation.IsOrdinary
      (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a))) :
    let H := D.codeTags C H₀ ζ δ
    let hOld := hH₀.trans (D.priorTags_subset ζ)
    let hH := D.codeTags_subset C H₀ hOld ζ δ
    let includeNode := stationaryTaggedSumInclusion hOld hH
      (show H₀ ⊆ H from fun _ h ↦ Or.inl h)
    ∃ assignment : StageCodeAssignment C (D.codeParameters C hC H hH) A includeNode
        ζ δ hζδ initialCode,
      CodeRepresentation.IsOrdinary
        (fun a : (C.stage δ).dense ↦
          Code.finite (assignment.code δ hζδ le_rfl a))
```

A sandbox `#print` of the imported declaration confirmed that the conclusion
is existential in `assignment`. It is not a universally quantified assignment
input. The `let` bindings compute data from the preceding inputs; they impose
no additional hypotheses.

## Hypothesis and conclusion correspondence

| Paper component | Lean counterpart | Assessment |
| --- | --- | --- |
| The fixed cardinal and test-family conditions, Definition 7.5 | `F : TestFamily`, `D.cardinal_eq` | `F` records uncountable regular `lam`, `lam ^ ℵ₀ = lam`, nontrivial Knaster factors of size at most `lam`, and their generating sets. `D.cardinal_eq` specializes to the fixed cardinal for `Iα`; it is not an added cardinal-arithmetic assumption. |
| The factors are `BA(Iα)` with their specified node generators | `D : InsertionTreeFamily F`, its `factorIso` and `generators_eq`, and `D.codeParameters` | The factor is order isomorphic to the actual source-tree algebra, and the designated generator set is exactly the image of its node generators. Parameter node names are the actual tree nodes. An order isomorphism of Boolean algebras preserves all Boolean operations. This allows small carrier representatives without changing equations. |
| Compatible insertion chain with complete ccc stages, designated dense algebras, successor insertion, and dense unions at limits | `C : InsertionChain F` | Explicit embeddings replace the paper's nested-carrier notation. Identity, composition, injectivity, and dense membership are recorded. `limit_union` gives backward membership in the union; `embedding_dense` gives forward membership. Join preservation of the recorded maps is also established in `InsertionChain.embedding_map_sSup`; it is not a missing new hypothesis. |
| Each insertion uses the actual previous dense algebra and specified factor generators | `hC : C.IsSourceCompatible`, passed to `D.codeParameters` | These are the two equalities implicit in Definitions 7.1 and 7.6 but absent from the generic chain-step record. They do not assume any code property. |
| Initial ordinary representation by finite codes | `initialCode`, `hinitial` | Correct. The domain is the actual dense Boolean algebra at `ζ`, and every value is a finite code. |
| Initial tree support consists of tags below the restart | `H₀`, `hH₀ : H₀ ⊆ D.priorTags ζ` | `priorTags` contains exactly the ordinal tags of insertion indices strictly below `ζ`. At the top stage it permits all tags below `λ`. |
| Enlarge the sum, keeping old summands and adding nonzero insertions in the segment | Computed `H := D.codeTags C H₀ ζ δ` | Exactly `H₀` union the tags of positive insertions with `ζ ≤ α` and `α+1 ≤ δ`. The final bound includes an insertion precisely when its successor stage is within the selected segment. |
| Literal inclusion of old codes into the enlarged sum | Computed `includeNode := stationaryTaggedSumInclusion ...` | Root is fixed. A nonroot node is read in its tagged summand and shifted at that same tag into the larger ambient scalar subtype. Underlying ordinal coordinates remain identical. No unconstrained inclusion or type-transfer hypothesis is accepted as input. |
| Actual stage marker and tagged generator nodes | Computed `D.codeParameters C hC H hH` | For every tag in `H`, these are the literal marker and first-coordinate shift. Every positive insertion in the segment has its tag in `H`, so the absent-tag root fallback cannot be used to code a genuinely new element. |
| The fresh `Base` and displayed `SΦ,p` syntax | `stageCodeAlphabet`, `stageCodeBase`, `StageCodeDescription.code` | Correct ordered finite syntax, with stage index supplied as a node rather than an alphabet symbol. |
| Each new code denotes its chosen expression in actual insertion elements | Existential witness fields `description`, `description_value`, `successor_code` | The target supplies a witness with these exact equations. Old inputs and pieces come from the old dense algebra; new inputs are piece meets with copied node generators. |
| Old elements, zero steps, and limits retain their codes | Witness fields `base_code`, `retain`, successor equations, `C.limit_union` | At a zero insertion the dense algebra is precisely the old one under `hC`. At a limit every dense element appears earlier and its code is retained. These are properties of the witness supplied by the conclusion. |
| The dense algebra has a representation by these codes | `∃ assignment : StageCodeAssignment ..., IsOrdinary ...` | Correct existence conclusion. The target proof obtains the witness from the separately stated `exists_stageCodeAssignment`; no assignment-existence assumption remains. |
| The resulting representation is ordinary | `CodeRepresentation.IsOrdinary` | Correct Definition 3.22 predicate, including every Boolean equation on arbitrary similar finite tuples. |
| Its codes are finite | The result uses `Code.finite` of a `FiniteCode` | Correct automatically for the existentially supplied assignment. |
| Initial segments and restarted chains | Arbitrary `ζ ≤ δ` | Includes the full chain by `δ = ⊤`, initial segments by a smaller `δ`, arbitrary restart `ζ`, and the base-only interval `δ = ζ`. These variants include existence as well as ordinariness. |

## Definition audit through Mathlib

This table audits the semantic definitions in the statement and in its bundled
data. Proof-only imports do not contribute additional hypotheses.

| Definition family and implementation | Paper definition and assessment |
| --- | --- |
| `CodeRepresentation.Assignment`, `IsOrdinary` in `Paper.BooleanAlgebra.CodeRepresentation` | Definition 3.22, p. 19: one code for each element; similar code tuples transfer every equality between two finite Boolean terms. No distinctness or nontriviality condition is silently imposed. |
| `FiniteBooleanTerm n`, `BooleanTerm`, `BooleanTerm.eval` | Definitions 2.8 and 2.15, pp. 5–8: variables, zero, one, complement, meet, and join. `Fin n` supplies ordered finite variables; `Fin r ⊕ Fin s` separates old and new inputs. Evaluation uses the actual Mathlib Boolean operations. |
| `CodeAlphabet`, `CodeAlphabet.language`, `FiniteCode`, `.node`, `.app` | Definition 3.18, p. 18. A countable symbol type with natural arities supplies Mathlib `FirstOrder.Language` function symbols. Mathlib `Term` is exactly a variable or a finite ordered function application, without algebraic quotienting. Empty alphabets and nullary symbols are allowed. |
| `CountableCode`, `Code`, `Code.finite`, `Code.IsFinite` | Definition 3.18: the countable form is an ordered natural-number sequence of pairs of finite codes, with a separate outer constructor. The target uses only the finite form; it makes no claim about the complete algebra outside the dense subalgebra. |
| `FiniteCodeShape`, `CountableCodeShape`, `CodeShape`, `ParameterList`, and the `.shape` / `.parameterList` functions | Definition 3.19, p. 18. Symbols, arities, and ordered argument blocks remain; each occurrence of a node becomes its own slot, retaining repetitions. The countable alternatives do not affect the finite-valued target. |
| `CodeShape.Address`, the `parameterAt` functions, `Code.jointParameterValues`, `CodeTupleSimilarFin` | Definition 3.20, pp. 18–19. Addresses identify tuple position and syntax path, with extra components for countable pairs. Equal shapes identify the same occupied addresses. Unoccupied addresses are padded with the common root on both sides; root is already a tree-language constant, so padding adds no information. Joint types retain tests between slots in different codes. |
| `Tree.QFFormula`, `QFType`, `qftpWith`, `qftp` | Definition 3.6, pp. 13–14. These are sets of true Mathlib first-order formulas satisfying `IsQF`. Empty parameter-name type means no additional parameters. Mathlib's falsum and implication express the source's Boolean combinations of atomic tests. Each formula uses finitely many variables even though the address type is infinite. |
| `Tree.language`, `FunctionSymbol`, `RelationSymbol`, `languageStructure` | Definition 3.5, pp. 12–13. Root and all restrictions are function symbols; predicates are finite/omega levels, initial segment, raw-prefix equality, sibling order, and actual-triple successor. Logical equality is Mathlib equality. |
| `Tree.Node.IsInitialSegment`, `EqualPrefix`, `SiblingLess`, `IsSuccessor` | Definitions 3.3–3.5: initial agreement at every existing position, equality of truncated raw lists, equal finite positive length with equal preceding prefix and ordered final scalars, and an actual triple with the selected restriction. The actual-triple condition prevents false successor tests at fixed restrictions. |
| `Tree`, `Tree.Node`, `root`, `Tree.Node.restrict`, `length`, `entry`, `rawPrefix` | Definition 3.3, pp. 11–12. A root-containing restriction-closed set and its membership subtype, with the inherited observations. Raw prefixes remain lists rather than nodes. |
| `Scalar`, `Triple`, `RawEntry`, `RawNode`, and raw-node observations/restrictions | Definition 3.3. Scalars are ordinal subtypes; triples are `Fin 3` order embeddings. Root, finite triple list followed by a scalar, and infinite triple sequence are separate constructors. Missing/scalar/triple entries are distinguished. A restriction selects one triple scalar and truncates, or fixes the node at a scalar or absent position. |
| `Cardinals.c`, `theta`, `lam` | Fixed choices after Definition 4.4, p. 23: Mathlib continuum, `2 ^ continuum`, and cardinal successor. `.ord` is the initial ordinal of the cardinal, not ordinal successor. |
| `stationaryFamily`, `stationarySuprema` | Lemma 4.9, p. 25: a family chosen once from the named disjoint-stationary-family theorem. Members lie above `theta`, have countable cofinality, and distinct sets are disjoint. Mathlib `IsStationary` means meeting every club; `IsClub` means closed under directed suprema and cofinal. `Ordinal.ToType.mk` is an order isomorphism with the bounded ordinal subtype. No stationary data is defined by `sorry`. |
| `branchSup`, `supremumSelectedCarrier`, `stationaryTree` | Definition 4.10, p. 26. Root and all finite nodes are present. Infinite nodes are precisely the consecutively increasing triples whose label supremum lies in the chosen `Sα`. Finite nodes have no unintended cross-coordinate increase condition. Carrier data are explicit; only tree-validity proofs are obtained from the named closure theorem. |
| `stationarySummands`, `stationaryTaggedSum`; `TaggedSum.labels`, `inclusion`, `blockEmbedding`, `shift`, `carrier`, `tree` | Definition 4.11, pp. 26–27. Each tag names the same `Iξ`, first-coordinate scalars translate by ordinal `λ·ξ+a`, later labels are unchanged, and the carrier is the common root plus shifted nonroot members. The enlarged ambient scalar set changes membership proofs only. Tree packaging uses this explicit carrier. Support and cuts are not used in this target's statement. |
| `stageCodeTaggedNode`, `stageCodeMarker` | Definition 7.11, p. 49. The former is the literal shift, including the common root. The latter is its image of the scalar-only node `(0)`, hence `(λ·ξ)`. Both definitions contain actual data. |
| `stationaryTaggedSumInclusion` | Definitions 4.11 and 7.11, pp. 27 and 50. Root maps to root. A nonroot member already contains a tagged representation in its membership proof; `Classical.choose` selects that existing tag/source-node pair, and the function shifts the same pair into the enlarged sum. Uniqueness of nonroot tagged representation ensures this is the literal inclusion. No arbitrary new data or existence hole is introduced. |
| `InsertionTreeFamily`, `.index`, `.tree`, `.tag` | Section 7.4, p. 49. The fixed-cardinal equality transports indices to the actual stationary tree family. `factorIso` identifies the tree algebra and `F.E α`; `generators_eq` identifies their specified generators as sets. `OrderIso` preserves Boolean structure. `.tag` is the ordinal represented by the transported index. |
| `InsertionTreeFamily.priorTags`, `priorTags_subset`, `codeTags`, `codeTags_subset` | Definition 7.11, p. 49. Earlier tags are exactly images of indices below the restart. The enlarged set is the old set union tags of nonzero insertions inside the interval. The subset lemmas only prove that these tags are below `λ`; their proof arguments change no node data. |
| `InsertionTreeFamily.summandNode`, `codeParameters` | Definition 7.11, pp. 49–50. `summandNode` keeps the unshifted raw node and transports membership to the same stationary tree named by its ordinal tag. `codeParameters` uses these actual tree nodes, the factor-isomorphism generator values, the literal marker, and literal tagged nodes. The root fallback applies only when the tag is absent. No positive insertion in the coded interval has an absent tag. |
| `InsertionChain.IsSourceCompatible` | Exactly equality of each successor's old dense subalgebra with the preceding chain dense algebra, and equality of its specified inserted generators with `F.GGenerators α`. These are source construction agreements, not extra representation assumptions. |
| `TestFamily`, `TestFamily.Index` | Definition 7.5, p. 46. Mathlib cardinal size, regularity, power, nontriviality, and the small ordered copy `lam.ord.ToType` express the stated assumptions. `InsertionTreeFamily` imposes the tree specialization required in Section 7.4. |
| `IsBooleanGenerating`, `IsKnaster`, `BooleanAlgebra.IsCCC`, `IsOrderDense` | Definitions 2.15, 6.14, 2.18, and 3.28/8.1. Respectively finite Boolean closure; uncountable compatible subfamilies; countability of pairwise disjoint positive sets; and a positive chosen element below every positive element. Mathlib sets, countability, pairwise predicates, and order supply the underlying notions. Repeated indices are allowed in the Knaster definition. |
| `TestFamily.factor`, `G`, `copyInclusion`, `copiedGenerator`, `GGenerators` | Definition 7.5. `Gα` is the countable Boolean coproduct of copies of `Eα`; copied generators use their actual canonical inclusion maps. Natural-number copy labels distinguish copies. |
| `booleanCoproductRelations`, `IsBooleanCoproduct`, `BooleanCoproductData`, `booleanCoproduct` | Definition 2.16, p. 8. Tagged factor elements satisfy exactly the internal zero/one/complement/meet/join equations, with generation and the unique extension property. Chosen coproduct data come from a named existence theorem. |
| `BooleanEquation`, `Satisfies`, `BooleanPresentation`, `BooleanPresentationData`, `booleanPresentation` | Definition 2.15, pp. 7–8. Finite terms, satisfaction, generation, and universal extension/uniqueness implement the presented algebra. The chosen presentation has exactly the prescribed relations; the data are not an unspecified object. |
| `Tree.algebraRelations`, `algebraData`, `Algebra`, `presentation`, `generator` | Definition 3.10, p. 15. Every node, including root and finite nodes, is a generator. For every infinite branch and level, the only relations are `xη ≤ xRes⁰η` and `xη ∧ xRes¹η ∧ xRes²η = 0`. There are no extra root or finite-node equations. |
| `InsertionChainIndex`, `zero`, `succ`, `InsertionStage`, `BooleanInsertion.toStage`, `InsertionChainStep`, `InsertionChain` | Definition 7.6, pp. 46–49. `WithTop F.Index` gives stages through `λ`. Stage maps are injective bounded lattice homomorphisms with identities and composition. Successor stages are transported literal insertion outputs, and limit stages contain exactly earlier dense images. Packaging varying carriers does not change the nested algebra construction. |
| `BooleanInsertionParameters`, `BooleanInsertion`, `booleanInsertion` | Definition 7.1, pp. 42–43. Parameters specify old dense algebra, insertion element, positive disjoint maximal labelled pieces, and inserted generators. Labels may be a finite or infinite subset of naturals. The zero branch is literally the old algebra/dense subalgebra with identity old map. The positive branch uses the source product/completion construction and the subalgebra generated by old images and local generators. |
| `insertionFactor`, `insertionCoproduct`, `insertionCompletion`, `positiveInsertionCarrier`, `positiveInsertionOld`, `positiveInsertionOldHom`, `positiveInsertionInserted`, `BooleanCompletionData`, `BooleanInterval` | Definitions 2.7, 6.1, 7.1 and its formula (2). The carrier is `(C ↾ ¬u) × completion((C ↾ u) * G)`. The old map restricts to both intervals; the inserted map is zero outside `u`. `Set.Iic` has relative unit `u` and complement `u ∧ ¬a`. Completion is an injective order-dense Boolean embedding into a complete Boolean algebra, chosen from a named existence theorem. |
| `stageCodePieces`, `StageCodeSymbol`, `.arity`, `stageCodeAlphabet` | Definition 7.11, pp. 49–50. Sorting distinct piece labels supplies the increasing piece block. The symbol separately retains every original ordered piece/copy pair and the entire finite Boolean term. Original symbols, unary `Base`, and insertion symbols are disjoint. Countability follows from finite syntax and finite lists; no stage index is a symbol. |
| `stageCodeInclude`, `stageCodeBase`, `stageCodeInsertion` | The displayed code construction of Definition 7.11. Old syntax embeds unchanged and is wrapped once. An insertion's argument order is marker, old inputs, distinct selected pieces, then generator nodes. `Fin.append` implements exactly these blocks. |
| `StageCodeParameters` | Node names, generator values/range, stage marker and tagged maps, and the two algebraic compatibility equalities. The target constructs this record with `D.codeParameters`; it accepts no arbitrary instance of it. |
| `StageCodeDescription`, `.pairs`, `piece_mem`, `pieceLabel`, `piece_dense`, `piece`, `value`, `code` | Definition 7.11. A finite term stores old dense inputs, actual piece-family labels, copy numbers, and node names. Its value uses actual old images and piece meets with copied generator values; its code replaces them by the displayed syntactic blocks. Sorting does not erase repeated generator inputs or copy numbers. |
| `InsertionChain.codeDenseMap`, `StageCodeAssignment` | Definition 7.11's retention and recursive equations. The map uses the actual embedding and dense-membership proof. The structure contains finite code functions at every stage in the interval, base/retention laws, and successor descriptions with value/code equalities. It specifies the witness now supplied existentially by the target. |

At the bottom of these definitions, Mathlib's `BooleanAlgebra`,
`CompleteBooleanAlgebra`, `BooleanSubalgebra` and its generated closure,
`BoundedLatticeHom`, ordinal/cardinal arithmetic, `OrderEmbedding`, `OrderIso`,
sets and subtypes carry their usual mathematical meanings. A bounded lattice
homomorphism between Boolean algebras preserves complement by uniqueness of
complements. Lists, finite sets, `Fin`, natural-number sequences, products,
sums, functions, and equality only encode the ordered data described above.

## Existence coverage and postponed proofs

The conclusion now provides the assignment and its ordinary property. The
target's proof invokes `Paper.exists_stageCodeAssignment`, which concludes
`Nonempty (StageCodeAssignment ...)` from the chain, its compatible syntactic
parameters, the initial finite codes, and the interval bounds. It then invokes
`Paper.tree_stage_codes_ordinary` on that witness and `hinitial`. Thus the
construction asserted by Definition 7.11 is represented by an actual
existence statement; no separately supplied assignment is a target hypothesis.

The helper `exists_stageCodeAssignment` is general in the node maps because
only syntactic/value coherence is asserted there. The transfer helper uses
the exact source tree interpretation and canonical inclusion. This does not
assert that collapsed arbitrary maps ordinarily represent an algebra.

The existential witness contains the choices and exact equations throughout
the selected interval, as Definition 7.11 specifies. This additional explicit
data do not strengthen the mathematical content beyond that construction:
the paper chooses the successor descriptions, retains old codes, and keeps
the same earlier code at a limit. Conversely the witness's final `code` field
is exactly a finite representation by the stage codes, so the conclusion is
not weaker than the source.

The two helper proofs are still postponed:

- `Paper.exists_stageCodeAssignment`, node `paper-7.11-assignment-existence`,
  module `Paper.Codes.StageAssignmentExistence`. Its docstring gives the
  transfinite construction, successor expression choices, zero-step case,
  limit coherence, and direct retention proof.
- `Paper.tree_stage_codes_ordinary`, node `paper-7.14-tree-transfer`, module
  `Paper.Codes.TreeStageOrdinary`. Its docstring gives the complete source
  induction: recover the last marker, transfer old tests by induction and
  copied-tree tests by the literal shift and signed-cell criterion, and apply
  Lemma 7.13.

Both are named theorem obligations with sources, natural-language proofs,
and matching DAG nodes. They are not data definitions with holes. The
target itself has no direct proof hole, but its axiom closure still includes
`sorryAx` through those helpers. Stage 2 semantic locking does not mark the
stage 3 proof obligations complete.

## Edge cases and verification

- Empty finite tuples and constant equations are included by `n = 0` in
  `IsOrdinary`. No positive tuple-length hypothesis was added.
- Repeated tuple entries, nodes, pieces, and copies remain permitted. A
  generator equal to a marker occupies a different syntax slot, as the paper
  requires. The common root is a legitimate generator node.
- Empty initial support still gives the common-root tree. At `ζ = 0` the
  earlier-tag condition forces this case, as Definition 7.11 requires.
- Zero old/new input counts and empty selected-piece lists have the displayed
  arities. Zero insertions introduce no new dense elements under `hC` and
  require no new tag. If every insertion in the interval is zero, `codeTags`
  is exactly `H₀`; this was independently checked in Lean.
- Arbitrary `ζ ≤ δ` covers the full final limit, initial segments, restarts,
  and the zero-length interval `ζ = δ`. Dense limit elements retain an earlier
  code under the assignment equations and `limit_union`.
- The old constant-root marker/tagging obstruction no longer applies to an
  active positive insertion: `codeTags` includes its tag and `codeParameters`
  then computes the literal maps. Independent checks verify active-tag
  membership, that a literal marker has length one and is not the root, and
  that the canonical old-sum inclusion fixes the root.

Validation was performed through the required compile-slot gate, with no raw
Lean CLI invocation. An exact sandbox copy of the target compiled in 1.3 s:

```text
SHEAF_GROUP=w020 tools/lean_file.sh lean/.sandbox/w020/review-paper-7.14/StageCodes.lean
```

It passed without diagnostics. The sandbox `Inspect.lean` imported the
accepted target module, printed the actual target type, checked the
assignment-existence theorem, and proved `Review714.literal_marker_length`,
`Review714.literal_marker_ne_root`, `Review714.inclusion_root`,
`Review714.active_tag_mem`, and `Review714.zero_insertions_tags`; its gated
compile passed in 1.3 s. All five diagnostic theorems use only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`. The diagnostic file
is not a library delivery. No new library theorem, axiom, or proof hole is
introduced by this review.

Reviewed source SHA-256 values:

```text
e31bcc9a80e49cf74d2e8f5edbcba8427f6a32e9bedf2abe70f9095bfdfd0642  Targets/StageCodes.lean
c1f61030d0dcb2ae205b063df0fd4d44728ee2231200fbca3d82a8b0328b01a0  Paper/Codes/TreeStageParameters.lean
ec6c58954534e6c05cbdaeb7f7eae679b7a99e16130ec84b0a1cf174ac05907a  Paper/Tree/StationarySumInclusion.lean
e6813c1ce22ba4d028c14f57a34875f4744c94dd5da2067dc3b306da15786f34  Paper/Codes/StageAssignmentExistence.lean
12c9fcbb10aedb2f5e54a51cdf380fa32b29ca8a7ca807aace6622591010e2fe  Paper/Codes/TreeStageOrdinary.lean
c359576f150699ad030d9ab77ffa1c7fb6a128b7e8f5cb64c50a7a66f90fc54a  Paper/Codes/Stage.lean
7c6ebcc3fc8ccc763a5236bd87354c9b6e9d8358e83931f0e01cab2835ba87d2  Paper/Codes/StageTreeParameters.lean
e6c4f998eed60ae4809c6c3acff7178ce02afa23fd11ab195773b060217132f6  Paper/BooleanAlgebra/CodeRepresentation.lean
ad706cee062aacaf8254e487e70dd91d3f1e4bec60ca1b66f655f348a2e68fec  literature/nonfree_tree_algebra_lecture.pdf
```

## Current-version re-review

This re-review checks the accepted binding
`Paper.exists_ordinary_tree_stage_codes` in `Targets.StageCodes`, not the
legacy `Paper.stage_codes_ordinary` or the earlier conditional-only
`Paper.stage_codes_ordinary_of_sourceCompatible`. The current task names
`Targets.StageCodes`; its `inputs_hash` and the independently recomputed
`tools.tasks.statement_hash` both equal **`49a6c9265f101da9`**. Thus this
verdict is tied to the current target and definition closure. The obsolete
claimed-task metadata warning in the earlier review no longer applies.

The source quotation, complete Lean statement, hypothesis/conclusion table,
definition audit, and edge-case analysis above were rechecked against the
current sources and the supplied PDF. Both sandbox compiles were rerun through
`tools/lean_file.sh`; the source hashes above still match. The review is staged
in the assigned sandbox's `files/coord/targets-review/paper-7.14.md`, and the
required delivery receipt is written at the absolute project delivery path.
No Lean source, DAG node, task metadata, review sidecar, or tool is changed by
this delivery.

Verdict: locked
