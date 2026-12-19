# Review of Proposition 3.29

Task: `review-paper-3.29`, stage 2. Reviewed declaration:
`Paper.Tree.conditional_exclusion`, in `lean/Targets/ConditionalExclusion.lean`.
This review compares the current statement and its definitions with the supplied
paper. No Lean declaration, definition, DAG node, or shared source was changed.

## Paper statement and Lean statement

Source: `literature/nonfree_tree_algebra_lecture.pdf`, printed page 21, which is
also PDF page 21, Proposition 3.29. The following transcribes the statement word
for word, joining the line-break hyphen in “assignment” and typesetting its
displayed mathematical notation:

> **Proposition 3.29 (Conditional exclusion).** Let \(I,J\) be trees. Suppose
> that for every assignment of codes \(g(v)\) over \(J\) to nodes \(v\in I\),
> finite when \(v\) is a branch, there are a branch \(\eta\) and a level
> \(n<\omega\) such that the three pairs
>
> \[
> \bigl(g(\eta),g(\operatorname{Res}^{m}_{n}(\eta))\bigr),
> \qquad m=0,1,2,
> \]
>
> are similar. If a Boolean algebra \(C\) has an ordinary representation over
> \(J\) that is finite on a dense subalgebra, then there is no Boolean embedding
> \(BA(I)\to C\).

The code alphabet is fixed earlier, in Definition 3.18 on page 18. The Lean
statement makes that fixed countable alphabet explicit as `A`; the paper's
dense subalgebra, called `A` in its proof, is called `S` in Lean.

The current declaration's complete signature, with its proof body omitted, is:

```lean
theorem Tree.conditional_exclusion
    {L : Set (Ordinal.{u})} (I : Tree L)
    {M : Set (Ordinal.{v})} (J : Tree M) (A : CodeAlphabet.{w})
    (hpair : ∀ g : I.Node → Code A J.Node,
      (∀ η : I.Node, η.length = Ordinal.omega0 → (g η).IsFinite) →
        ∃ (η : I.Node) (_ : η.length = Ordinal.omega0) (n : ℕ),
          ∀ m : Fin 3,
            CodeTupleSimilarFin
              (fun i : Fin 2 ↦ if i = 0 then g η else g (η.restrict n 0))
              (fun i : Fin 2 ↦ if i = 0 then g η else g (η.restrict n m)))
    {C : Type z} [BooleanAlgebra C]
    (c : CodeRepresentation.Assignment J A C) (hc : CodeRepresentation.IsOrdinary c)
    (S : BooleanSubalgebra C) (hS : IsDenseSubalgebra S)
    (hfinite : CodeRepresentation.IsFiniteOnSubalgebra c S) :
    ¬ ∃ h : BoundedLatticeHom I.Algebra C, IsBooleanEmbedding h
```

It is in namespace `Paper`, with independent universe parameters `u v w z`.

## Every hypothesis and conclusion

| Paper | Lean counterpart | Assessment |
| --- | --- | --- |
| Trees \(I,J\) | `{L}`, `I : Tree L`, `{M}`, `J : Tree M` | Each has its own set of ordinal labels. There is no relation required between the label sets. Definition 3.3 is audited below. |
| The previously fixed countable alphabet | `A : CodeAlphabet` | The symbols are at most countable and each has a natural-number arity, as in Definition 3.18. The statement is uniform in the choice of that alphabet. |
| Every assignment of codes to all nodes of \(I\), over \(J\) | `∀ g : I.Node → Code A J.Node` | This is an arbitrary function on the whole node type, including the root, with no injectivity, shape, or compatibility requirement. |
| Codes finite when the source node is a branch | `∀ η, η.length = Ordinal.omega0 → (g η).IsFinite` | Exactly the branches have length `omega0`; no finiteness condition is imposed on other nodes. |
| There are a branch \(\eta\) and a level \(n<\omega\) | `∃ η, ∃ (_ : η.length = Ordinal.omega0), ∃ n : ℕ` | The branch belongs to `I`. A natural number represents exactly a finite level. Witnesses are chosen after the entire assignment `g`, as in the paper. |
| The pairs have first entry \(g(\eta)\) and second entry \(g(\operatorname{Res}^{m}_{n}(\eta))\) | The two `Fin 2` functions | Slot zero is the common branch code and slot one is the chosen restriction code, with the paper's order preserved. |
| All three pairs, for \(m=0,1,2\), are similar | `∀ m : Fin 3, CodeTupleSimilarFin pair₀ pairₘ` | `Fin 3` has exactly those three values. Similarity is an equivalence relation: it is a conjunction of pointwise shape equality and equality of quantifier-free truth records. Comparing every pair with the zeroth pair is equivalent to all three being similar. The comparison for `m=0` adds only a reflexive instance. |
| \(C\) is a Boolean algebra | `{C : Type z} [BooleanAlgebra C]` | No nontriviality, completeness, chain condition, or cardinal bound is assumed. Mathlib's extra derived operations do not strengthen the notion; see below. |
| \(C\) has an ordinary representation over \(J\) | `c : CodeRepresentation.Assignment J A C`, `hc : ...IsOrdinary c` | This supplies a witness for the paper's existential premise. Universal quantification over all witnesses gives the same implication from existence, since the conclusion does not depend on the witness. |
| That representation is finite on a dense Boolean subalgebra | `S : BooleanSubalgebra C`, `hS : IsDenseSubalgebra S`, `hfinite : ...IsFiniteOnSubalgebra c S` | These use the same assignment `c`. The density and finiteness formulas are exactly Definitions 3.28 and 3.22. There is no condition on codes outside `S`. |
| No Boolean embedding \(BA(I)\to C\) | `¬ ∃ h : BoundedLatticeHom I.Algebra C, IsBooleanEmbedding h` | `I.Algebra` is precisely the presentation from Definition 3.10. The homomorphism preserves all Boolean operations, and `IsBooleanEmbedding` means injectivity, as in Definition 2.5. |

## Definitions, traced to Mathlib

### Nodes, trees, and restrictions

The relevant files are `Paper/Tree/NodeData.lean`, `Restriction.lean`, and
`Basic.lean`. Their source is Definition 3.3, page 11, with the raw-prefix
examples on page 12.

| Definition | Paper correspondence and representation differences |
| --- | --- |
| `Scalar L`, `Triple L` | A scalar is the membership subtype of the ordinal set `L`. A triple is Mathlib's `OrderEmbedding (Fin 3) (Scalar L)`, which for these linear orders is exactly an increasing ordered triple of scalars. There is no condition comparing entries at different positions of a node. |
| `RawNode L` | Its constructors are the root, a finite list of triples followed by one scalar, and an `ℕ`-indexed sequence of triples. These are exactly the three source forms. In particular, a raw prefix ending in a triple does not become an additional node form. |
| `RawEntry`, `RawNode.entry` | `Option (Triple L ⊕ Scalar L)` tags the two entry kinds and uses `none` for a missing position. Terminal entries contain their triples, then their scalar, then missing entries; branches have a triple at every natural position. The tags preserve the paper's distinction between triples, scalars, and missing positions. |
| `RawNode.length`, `Tree.Node.length` | The lengths are zero, `triples.length + 1`, and Mathlib's ordinal `omega0`. Thus `length = omega0` selects precisely the branch constructor. The finite count includes the terminal scalar, as the paper's examples require. |
| `RawNode.rawPrefix`, `Tree.Node.rawPrefix` | `List.take` truncates a terminal list; `List.ofFn` takes the first `i` branch triples. This retains the whole finite node when `i` exceeds its length. Root prefixes are empty. The result is a raw list of tagged entries. |
| `RawNode.restrict` | At a triple in position `i`, keep the first `i` triples and append the `m`-th scalar of that triple. At a scalar or missing position return the original node. At a branch this always produces the required finite terminal node. This is the source's total `Res` operation, including its fixed-point convention. |
| `Tree L`, `Tree.Node`, `Tree.root`, `Tree.Node.restrict` | The carrier is a set of raw nodes, required only to contain the root and to be closed under every restriction. Nodes are its membership subtype. The induced restriction uses the closure proof and has exactly the raw restriction value. No prefix-closure, branch-existence, height, or extra richness assumption is added. |

The foundational representations here are Mathlib's `Ordinal`, its natural
ordinal casts and `omega0`, `OrderEmbedding`, `Fin`, and the standard set,
subtype, list, sum, and option types. They encode the source data directly.

### The language and quantifier-free type

`Paper/Tree/Language.lean` implements Definition 3.5, page 12:

| Definition | Meaning |
| --- | --- |
| `Tree.FunctionSymbol`, `Tree.language` | The root is a nullary function; restrictions are unary functions indexed by `i : ℕ` and `m : Fin 3`. Logical equality comes from Mathlib's first-order syntax. |
| `Tree.RelationSymbol`, `Tree.languageStructure` | The unary tests are each finite level and the omega level; the binary tests are initial segment, equal raw prefix, sibling order, and actual-triple successor. Interpretation uses the corresponding existing node operations. |
| `Tree.Node.IsInitialSegment` | Length comparison and equality of every entry in the shorter node, exactly the initial-segment test. |
| `Tree.Node.EqualPrefix` | Equality of the two truncated raw-prefix lists. Short nodes are handled by truncation, as explicitly specified in the source. |
| `Tree.Node.SiblingLess` | Both nodes have the same finite positive length, identical raw prefixes before their final scalars, and strictly ordered final scalars. |
| `Tree.Node.IsSuccessor` | The second node has an actual triple at `i`, and the first node is its `m`-restriction. A scalar or missing position does not count as a successor, even if restriction fixes it. |

`Paper/Tree/QuantifierFreeType.lean` implements Definition 3.6, page 13.
`Tree.QFFormula ι π` is the subtype of Mathlib formulas on disjoint slot and
parameter names `ι ⊕ π` satisfying `IsQF`. `Tree.QFType` is a set of those
formulas. `Tree.qftpWith` includes exactly the formulas realized by the supplied
slot and parameter values; `Tree.qftp` specializes the parameter type to
`Empty`, so it adds no parameter names. Set equality is therefore equality of
the complete truth records, including falsity by nonmembership.

At the Mathlib boundary these are `FirstOrder.Language`, `Structure`, finite
`Term`, `Formula`/`BoundedFormula`, `IsQF`, and `Realize`, from
`ModelTheory/{Basic,Syntax,Complexity,Semantics}.lean`. There are no quantified
formulas in `IsQF`. Its falsum and implication constructors express exactly
finite Boolean combinations of atomic tests; the source's and, or, and not
express them in return. Falsum is also expressible as the negation of root
equality. Since the only nonconstant functions are unary restrictions, the
terms are exactly the starting names or root followed by finitely many
restrictions. Arbitrary slot types merely rename the paper's ordinal-indexed
slots; the language does not have a relation on slot indices themselves.

### Codes, shapes, and similarity

`Paper/Codes/Basic.lean` implements Definition 3.18, page 18.
`CodeAlphabet` has a symbol type, its `Countable` witness, and an arity in `ℕ`
for each symbol. `CodeAlphabet.language` puts the symbols of arity `n` in the
`n`-ary function family and has no relation symbols. A `FiniteCode` is the
Mathlib term type with tree nodes as variables. Its `node` and `app` operations
are term variables and ordered function applications. This is finite syntax,
with nullary symbols permitted, and imposes no algebraic equations.
`CountableCode` records an ordered sequence
`ℕ → FiniteCode A J × FiniteCode A J`; it corresponds exactly to
`Sup((τₙ, τ'ₙ)ₙ<ω)`. Its components are finite, so there is no nested countable
code. `Code.finite` and `Code.countable` keep the two outer forms disjoint.
`Code.IsFinite` is true exactly for the finite constructor; a `Sup` code
remains countable even if its sequence repeats a single pair.

`Paper/Codes/Shape.lean` implements Definition 3.19, page 18.
`FiniteCodeShape`, `CountableCodeShape`, and `CodeShape` retain every function
symbol, argument position, ordered pair, and sequence index while replacing
each node occurrence with a slot. Their `ParameterList` definitions and the
corresponding `FiniteCode`, `CountableCode`, and `Code` `shape` and
`parameterList` functions retain every occurrence, including repeated nodes.
The lists are represented by nested, shape-indexed fillings rather than flat
ordinal-indexed lists. For finite applications they retain argument order;
for countable codes they retain sequence order and the first member before
the second member of each pair. `CodeParameterBlock` and
`Code.jointParameterList` package these blocks in code-tuple order. These
are representations of the same slots, not identifications of repeated
values or new equations on codes.

The target uses the finite-tuple interface `CodeTupleSimilarFin` in
`Paper/Codes/Similarity.lean`, implementing Definition 3.20, page 18. A common
`Fin n` index already supplies equal code-tuple lengths. The first conjunct
requires corresponding shapes to be equal. The second conjunct requires
equality of `Tree.qftp` of `Code.jointParameterValues`, so all tests between
parameters in different codes, as well as within each code, are included.

There is one further representation difference that needs justification:
`CodeShape.Address` is `ℕ × Bool × List ℕ`. The first coordinate chooses a
countable pair, the Boolean chooses its member, and the list is the finite
application path. `FiniteCodeShape.parameterAt`,
`CountableCodeShape.parameterAt`, and `CodeShape.parameterAt` return the
parameter at a valid slot and `none` at any other address. For finite codes
only pair index zero and the first-member tag are valid.
`Code.parameterAt` turns `none` into the tree root.
`Code.jointParameterValues` thus uses a common index
`Fin n × CodeShape.Address`, including root padding, instead of the source's
flattened joint list.

This difference changes no similarity comparison. Once corresponding shapes
are equal, the valid addresses are identical on both sides. Each actual node
occurrence has exactly one valid address, in a correspondence determined by
the shape with the occurrence in the paper's reading order. It does not
matter if several occurrences have the same node value: their addresses and
source slots remain distinct. Any source formula on those slots can be
renamed to the matching valid addresses. Conversely, any formula on the full
address index uses only finitely many addresses; replace each invalid-address
variable by the root constant and each valid-address variable by its matching
source slot. This gives a source formula with the same value on both tuples.
Consequently equality of the padded types is equivalent in both directions
to equality of the source joint-list types. The root is already a constant
of Definition 3.5, so the padding adds no unnamed parameter. This also covers
codes with no node slots and countable codes with only finitely many slots.

### Ordinary representation and density

`Paper/BooleanAlgebra/CodeRepresentation.lean` implements Definition 3.22,
page 19. `Assignment J A C` is exactly `C → Code A J.Node`.
`IsOrdinary c` ranges over every `n : ℕ`, both tuples `Fin n → C`, and every
pair of `FiniteBooleanTerm n`, requiring

```text
similar code tuples → (t.eval x = t'.eval x ↔ t.eval y = t'.eval y).
```

This is the source's complete Boolean-equation test, with no condition that
the codes themselves be finite. `IsFiniteOnSubalgebra c S` is exactly
`∀ x, x ∈ S → (c x).IsFinite`.

`FiniteBooleanTerm n`, from `Paper/BooleanAlgebra/FiniteTerms.lean`, is the
specialization `BooleanTerm (Fin n)`. `BooleanTerm`, from `Presentation.lean`,
has precisely variables, bottom, top, complement, binary meet, and binary join.
Its structural `eval` substitutes variables and interprets these six
constructors by the corresponding Boolean operations. This is Definition
2.8, pages 5–6, also used for Definition 2.15. Constants are available for
`n=0`. No equations or inequalities between `C`-elements have been omitted.

`IsDenseSubalgebra`, from `DenseSubalgebra.lean`, is the abbreviation
`IsOrderDense (S : Set C)`. `IsOrderDense`, from `OrderDensity.lean`, is

```text
∀ x, ⊥ < x → ∃ b ∈ S, ⊥ < b ∧ b ≤ x.
```

This is exactly Definition 3.28, page 21. In a Boolean algebra `⊥ < x` means
`x ≠ ⊥`, so the paper's notation `0 < x` and its positive elements agree.
The witness may equal `x`; strict inequality below `x` is not required.

### Tree algebra, Boolean structures, and embeddings

`Paper/Tree/Algebra.lean` implements Definition 3.10, page 15.
`Tree.algebraRelations` contains exactly these two equations for every
branch `η` and every `i : ℕ`:

```text
x_η ⊓ x_(η.restrict i 0) = x_η,
(x_η ⊓ x_(η.restrict i 1)) ⊓ x_(η.restrict i 2) = ⊥.
```

The first is precisely the source inequality; the second is its zero meet.
The symbols are all nodes of `I`, including the root and finite nodes, while
only branches impose these relations. `Tree.algebraData` applies the existing
`booleanPresentation` constructor to this exact relation set.
`Tree.Algebra` is its carrier; `Tree.algebraBooleanAlgebra` supplies its
Boolean structure. `Tree.presentation` and `Tree.generator` project the
same presentation and its distinguished generators.

The presentation chain reaches `Paper/BooleanAlgebra/Presentation.lean`,
`TermSyntax.lean`, `CoordinateSemantics.lean`, and `PresentationExistence.lean`.
`BooleanEquation` is a pair of finite terms, `Satisfies` is equality of their
evaluations, and `SatisfiesBooleanRelations` quantifies this over the relation
set. `IsBooleanGenerating` asserts generation under the Boolean operations.
`BooleanPresentation` bundles generators, the prescribed relations,
satisfaction, generation, extension of satisfying assignments, and uniqueness.
`BooleanPresentationData R` includes the equality of its relation set with
`R`, so no extra relation is hidden in `Tree.algebraData`.

The named theorem `booleanPresentation_nonempty` constructs the coordinate
presentation of Definition 2.15 and the paragraph following it, page 8.
`BooleanSatisfyingAssignment R` is the subtype of assignments of the symbols
to Mathlib's two-element Boolean algebra `Bool` satisfying every relation;
`booleanCoordinate R s` is the subset where the symbol has value `true`.
The witness carrier is the subtype of the Boolean subalgebra of the power
set of these assignments generated by all coordinate subsets. At the
Mathlib boundary, `BooleanSubalgebra.closure` is the least subalgebra
containing the given set, and `Set` carries intersection, union, and
complement as its Boolean structure. This is exactly the source's concrete
construction. The theorem is proved in the inspected source.

`booleanPresentation` uses `Classical.choice` on that named existence theorem,
and its data is constrained by the full presentation property. Its interface
states extension to target carriers in the presentation universe. This does
not change the presented algebra: the coordinate construction is explicit,
and any presentation satisfying those fields is uniquely isomorphic to that
construction in the same universe. The coordinate construction's
well-defined-substitution theorem `BooleanTerm.eval_eq_of_coordinate_eq`
allows an independent universe for the target algebra. Thus no cardinal or
universe restriction is imposed on the `C : Type z` in Proposition 3.29.
The selected presentation introduces neither unknown data nor additional
equations.

Mathlib's `BooleanAlgebra` in `Order/BooleanAlgebra/Defs.lean` is a bounded
distributive lattice with a complement, exactly Definition 2.3, page 4.
Its set-difference and Heyting-implication operations are required to be the
derived expressions using meet, join, and complement; they add no condition
on the source Boolean algebra. `BooleanSubalgebra` in
`Order/BooleanSubalgebra.lean` is a subset closed under meet, join, and
complement and containing bottom. It also contains top, the complement of
bottom. Its subtype has the inherited Boolean structure, precisely the
subalgebra in Definition 2.5, page 4.

`BoundedLatticeHom` in `Order/Hom/BoundedLattice.lean` preserves bottom,
top, meet, and join. Mathlib's `map_compl'` gives complement preservation
between Boolean algebras by uniqueness of complements, exactly the argument
following Definition 2.5. `Paper.IsBooleanEmbedding` in
`Paper/BooleanAlgebra/Hom.lean` is `Function.Injective`. The concluding
existential therefore ranges over exactly Boolean embeddings, not a
restricted family of continuous or complete homomorphisms.

## Edge cases and validation

The root is in every tree and is among the nodes assigned codes and used as
algebra generators. A source tree with no branches cannot satisfy `hpair`:
the constant finite root code over `J` is an admissible assignment, but no
branch witness can exist. This agrees with the paper rather than adding an
implicit branch-existence hypothesis. Finite-node codes may be countable;
branch codes must have the finite constructor. Empty parameter lists,
repeated parameters, root-valued parameters, zero-arity code symbols, empty
Boolean tuples, and the reflexive `m=0` comparison are all retained.
The trivial target Boolean algebra is allowed; the density condition is
then vacuous, exactly as its displayed source definition requires.

The statement was read against both the locally supplied extracted text
and a fresh `pdftotext -f 21 -l 21 -layout` extraction of the PDF. The Lean
signature above was checked against the current target source and the
elaborated declaration. A sandbox-only `Audit.lean` was compiled by
`tools/lean_file.sh` with the assigned group `w002`; it passed in 1.3 seconds
with no warnings or errors. It verified reflexivity, symmetry, and
transitivity of `CodeTupleSimilarFin`, and the definitional equalities for
density, finiteness on a subalgebra, and embedding injectivity. No ungated
Lean compiler or whole-library build was used.

The axiom queries for `Tree.algebraData`, `CodeTupleSimilarFin`, and
`CodeRepresentation.IsOrdinary` list only `propext`, `Classical.choice`, and
`Quot.sound`. The compiled target still inherits `sorryAx` from its proof
dependencies. Its current source proof has no local `sorry`. This review
locks the meaning of its statement; it does not certify the separate final
proof-completion criterion. No hollow data definition was found on the
reviewed statement path. No new declaration or postponed proof was added.

Every source hypothesis and part of the conclusion is present. All
representation differences above preserve the source definitions; no added
hypothesis, dropped condition, weakened conclusion, or different notion was
found.

Verdict: locked
