# Review of Proposition 7.21

Task: `review-paper-7.21`, stage 2, task input hash `dfab2b7a426b3a8f`.
Reviewed target binding: `Paper.treeAlgebra_not_embeddable_complementary_interval_of_sourceCompatible`
in `lean/Targets/ComplementaryIntervalOmission.lean`, as recorded by
`dag/nodes/paper-7.21.json`. This review concerns the statement and the definitions
in its type; it does not certify its postponed proof.

The current target matches Proposition 7.21. In particular, its explicit `hchain`
requires the old dense algebra and specified generators at every successor to
be the ones required by Definition 7.6. These requirements repair the mismatch
identified in the previous review of the legacy declaration without the
`_of_sourceCompatible` suffix. The legacy declaration is not the target binding
reviewed here.

## Paper statement

Source: `literature/nonfree_tree_algebra_lecture.pdf`, printed page 56 (PDF page
56), Section 7.6, Proposition 7.21; the proof continues on page 57. The following
is the complete statement, word for word, with mathematical typography
transcribed into inline notation:

> Proposition 7.21 (Omission on the complementary interval). Take the family
> Eγ = BA(Iγ) obtained from the trees of Definition 4.10 by Definition 3.10. In
> any insertion chain for this family with A0 countable, if uγ is the element
> chosen at stage γ, then Eγ does not embed into Cλ ↾¬uγ.

Definition 7.6 on page 46 says to obtain the successor pair by inserting Gα
as in Definition 7.1, using its generators from Definition 7.5. At a nonzero
limit it takes the union of the earlier dense algebras and its completion,
with compatible stage maps. In particular, Definition 7.1 on page 43 uses the
preceding dense algebra A, and its zero case retains the pair (A,C).

## Lean statement

The declaration is in namespace `Paper`, with universe parameter `u`:

```lean
theorem treeAlgebra_not_embeddable_complementary_interval_of_sourceCompatible
    {F : TestFamily.{u}}
    (hlam : F.lam = Cardinals.lam.{u})
    (hTree : ∀ γ : F.Index,
      ∃ e : Tree.Algebra (stationaryTree (cast
          (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ)) ≃o F.E γ,
        F.generators γ = e '' Set.range (Tree.generator
          (stationaryTree (cast
            (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ))))
    (chain : InsertionChain F)
    (hchain :
      (∀ α : F.Index,
        (chain.successor α).parameters.oldDense =
          (chain.stage (α : InsertionChainIndex F)).dense) ∧
      (∀ α : F.Index,
        (chain.successor α).parameters.generators = F.GGenerators α))
    (hA0 : Set.Countable (chain.initial.dense : Set chain.initial.Carrier))
    (γ : F.Index) :
    let uγ : (chain.stage (γ : InsertionChainIndex F)).Carrier :=
      (chain.successor γ).parameters.element
    let uγFinal : (chain.stage (⊤ : InsertionChainIndex F)).Carrier :=
      chain.embedding (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top uγ
    ¬ ∃ f : BoundedLatticeHom
        (Tree.Algebra (stationaryTree (cast
          (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ)))
        (BooleanInterval (uγFinal)ᶜ),
      Function.Injective f
```

Only the signature is reproduced; the library proof is currently `by sorry`.

## Hypotheses and conclusion

| Paper | Lean | Match |
|---|---|---|
| The cardinal λ already fixed for Definition 4.10 | `hlam : F.lam = Cardinals.lam` | Exact equality with the fixed cardinal, not a new cardinal assumption. |
| The fixed test algebras Eγ = BA(Iγ), with the node generators | `hTree`, for every γ, gives an order isomorphism from that tree algebra to `F.E γ`, and identifies `F.generators γ` with the image of the tree-generator range | An isomorphic presentation of precisely the same algebras and generating sets. |
| An insertion chain for this family | `chain : InsertionChain F`, together with `hchain` | The bundled chain gives the stage algebras and maps; `hchain` supplies the two source successor identifications missing from the bundle alone. |
| At each successor use the preceding dense algebra | First conjunct of `hchain` | Exactly `parameters.oldDense = (chain.stage α).dense`. The insertion pieces and the generated successor subalgebra therefore use that algebra. |
| Use the generators of Gα specified in Definition 7.5 | Second conjunct of `hchain` | Exactly `parameters.generators = F.GGenerators α`, the copied tree generators. |
| A0 countable | `hA0` | Countability of its underlying subset of C0, equivalently of the carrier of the subalgebra; finite algebras are included. |
| Every insertion stage γ < λ | `γ : F.Index` | The ordered copy of all ordinals below the initial ordinal of λ. |
| uγ is the element chosen at stage γ | First `let`, selecting `(chain.successor γ).parameters.element` | The actual insertion input in Cγ. |
| Old elements are identified with their images in the final stage | Second `let`, using `chain.embedding le_top` | The compatible inclusion into Cλ is written explicitly. |
| The interval Cλ ↾¬uγ | `BooleanInterval (uγFinal)ᶜ` | Complement is taken in Cλ first, and then the relative interval is formed. |
| Eγ does not embed into that interval | `¬ ∃ f : BoundedLatticeHom ... ..., Function.Injective f` | Precisely the absence of a unital injective Boolean homomorphism. No completeness condition is imposed on this homomorphism. |

An order isomorphism between Boolean algebras preserves bottom, top, finite
meet, finite join, and complement. Composing with `e` or `e.symm` in `hTree`
therefore identifies embeddings from the displayed tree algebra with embeddings
from `F.E γ`. Using the tree presentation in the conclusion changes no assertion.
The index `cast` transports along the cardinal equality and preserves the
represented ordinal. The `let` bindings introduce names, not hypotheses.

The structural hypotheses in `TestFamily` are those of Definition 7.5. For
the family fixed in Proposition 7.21 they follow from the preceding construction
(the cardinal bounds of Lemma 4.5, the node count following Definition 4.10,
and the tree-algebra chain-condition results). Bundling these facts does not
add a restriction to the family in the proposition. The stage ccc and density
fields likewise record invariants of the insertion construction.

## Definitions, traced to Mathlib

1. **Boolean algebras, subalgebras, and maps.** Mathlib's `BooleanAlgebra`
   is the paper's bounded distributive complemented lattice; `CompleteBooleanAlgebra`
   supplies joins and meets of all subsets. `BooleanSubalgebra` contains the
   constants and is closed under the finite Boolean operations. These match
   Definitions 2.1--2.5 and 6.1. `BoundedLatticeHom` in
   `Mathlib/Order/Hom/BoundedLattice.lean` preserves bottom, top, binary meets,
   and binary joins. Its theorem `map_compl'` gives preservation of complement,
   just as the paragraph following Definition 2.5 on page 4 does. Adding
   Mathlib's `Function.Injective` is exactly the definition of an embedding.
   Preservation of infinite joins is not required in the conclusion.

2. **The cardinal parameters and index copies.** In
   `Paper/SetTheory/Cardinals.lean`, `c` is Mathlib's continuum, `theta = 2 ^ c`,
   and `lam = Order.succ theta` in the cardinal order. These are c = 2^ℵ₀,
   θ = 2^c, and λ = θ⁺ fixed on page 23. `Cardinal.ord` takes the initial
   ordinal of the cardinal. `Ordinal.ToType` is Mathlib's small ordered copy
   of the ordinals strictly below that ordinal, with its canonical order
   isomorphism `Ordinal.ToType.mk`. Thus `F.Index` has exactly the indices of
   Definition 7.5. The use of a cardinal successor here does not replace it
   by an ordinal successor. `WithTop F.Index` adds the final index λ, and
   nothing between the earlier stages.

3. **The stationary sets.** `stationaryFamily` in `Paper/Tree/Stationary.lean`
   chooses once from the named theorem `exists_disjoint_stationary_family` in
   `Paper/SetTheory/DisjointStationary.lean`. Its full specification is the
   family of Lemma 4.9 on page 25: one stationary set per γ < λ, pairwise
   disjoint, all members strictly above θ with cofinality ℵ₀. Mathlib's
   `IsStationary` means meeting every club. `IsClub` means `DirSupClosed` and
   `IsCofinal`; on this linear order without a greatest point these are the
   nonempty-supremum closure and strict unboundedness of Definition 4.6.
   `stationarySuprema` takes the image under the canonical map to ordinals.
   It neither enlarges the selected sets nor imposes an extra branch condition.
   The paper fixes a family supplied by Lemma 4.9 rather than a particular
   enumeration algorithm, so classical choice of such a family is faithful.

4. **Raw nodes and restrictions.** `Scalar L`, `Triple L`, and `RawNode L`
   in `Paper/Tree/NodeData.lean` encode Definition 3.3 on page 11.
   A scalar is the subtype of labels in L. A triple is an order embedding
   `Fin 3 ↪o Scalar L`, hence exactly three strictly increasing labels.
   A raw node is the root, a finite `List` of triples followed by a scalar,
   or an `ℕ`-indexed sequence of triples. Lengths are zero, list length plus
   one, and ω. `RawNode.restrict` in `Paper/Tree/Restriction.lean` keeps the
   first i triples and appends entry m at a triple position; at a scalar or
   missing position it fixes the node. These are the total source restrictions.
   Lists, natural numbers, `Fin`, order embeddings, subtypes, and ordinal
   length are Mathlib/Lean's ordinary underlying constructions. The auxiliary
   option/sum tags distinguish the kinds of entries without identifying them.

5. **Trees and selected branches.** `Tree` in `Paper/Tree/Basic.lean` is a
   set of raw nodes containing the root and closed under every restriction;
   `Tree.Node` is its membership subtype. `Tree.Node.restrict` is the raw
   restriction with its membership proof. `supremumSelectedCarrier` in
   `Paper/Tree/SupremumSelected.lean` contains all root and finite nodes,
   and precisely the branches satisfying `a(n,2) < a(n+1,0)` and the allowed
   supremum condition. `branchSup` is Mathlib's ordinal supremum of the range
   indexed by `ℕ × Fin 3`. The range is bounded by λ in this application.
   Within-triple inequalities are already in `Triple`. `stationaryTree`
   uses labels `Set.Iio Cardinals.lam.ord` and this explicit carrier with
   allowed set `stationarySuprema γ`. This is exactly Definition 4.10 on
   page 26, including finite nodes whose last scalar lies below an earlier
   label. Its restriction-closure proof supplies only a proposition, not
   unknown carrier data.

6. **Finite terms and presentations.** `BooleanTerm`, `BooleanEquation`,
   `BooleanTerm.eval`, and `BooleanEquation.Satisfies` in
   `Paper/BooleanAlgebra/Presentation.lean` give finite expressions and equality
   of their evaluations. `IsBooleanGenerating` states closure generation by
   the distinguished family under bottom, complement, binary meet and join;
   top is included as the complement of bottom. `BooleanPresentation` requires
   satisfaction, generation, and the unique extension of each satisfying
   assignment. `BooleanPresentationData` in `PresentationExistence.lean`
   records the prescribed relation set exactly. `booleanPresentation` chooses
   from its named existence theorem, whose construction is the Boolean
   subalgebra of the powerset of satisfying `Bool`-valued assignments generated
   by coordinate subsets. This is Definition 2.15 and its concrete construction
   on pages 7--8. The same-universe formulation of the extension property is
   a carrier convention: finite-term generation and two-valued separation give
   the same presentation for targets in other universes as well.

7. **The tree algebra and its generators.** `Tree.algebraRelations` in
   `Paper/Tree/Algebra.lean` has exactly the two relations
   `xη ⊓ x(Res⁰ᵢ η) = xη` and
   `xη ⊓ x(Res¹ᵢ η) ⊓ x(Res²ᵢ η) = ⊥`, for every branch η and i < ω.
   Branches are selected by `η.length = Ordinal.omega0`. `Tree.algebraData`
   applies the presentation constructor; `Tree.Algebra` is its carrier,
   `Tree.algebraBooleanAlgebra` its Boolean structure, and `Tree.generator`
   its generator function on all nodes, root and finite nodes included.
   There is no root relation, no relation imposed merely by finite length,
   and no extra quotient. These are precisely Definition 3.10, equation (1),
   on page 15. The carrier universe may be larger than the test algebra's;
   `hTree` explicitly identifies them by an isomorphism. This resizing changes
   no Boolean operation, generator, or embedding assertion.

8. **Test families and their chain conditions.** `TestFamily` in
   `Paper/BooleanAlgebra/TestFamily.lean` records an uncountable regular λ
   with `λ ^ ℵ₀ = λ`, Boolean algebras Eγ, their nontriviality, Knaster
   property, cardinality at most λ, and specified generating sets. This
   matches Definition 7.5 on page 46. `IsKnaster` in `Knaster.lean` asks that
   every uncountable indexed family of nonzero elements have an uncountable
   set of pairwise compatible indices, allowing repetitions, exactly as in
   Definition 6.14. Testing index types in the carrier universe suffices:
   any uncountable family has a first-uncountable-sized subfamily. `IsCCC`
   in `CCC.lean` requires every set of disjoint nonzero elements to be
   countable, matching Definition 2.18. `IsOrderDense` in `OrderDensity.lean`
   means that every positive x bounds a positive member of the designated
   subset, matching Definitions 3.28 and 8.1. Countability, cardinality,
   disjointness, pairwise relations, and order are Mathlib's standard notions.

9. **The inserted factors.** `TestFamily.factor` chooses the Boolean coproduct
   of the `ℕ`-indexed constant family Eγ. `G`, `copyInclusion`,
   `copiedGenerator`, and `GGenerators` give its carrier, factor maps, copied
   specified generators, and their range. `booleanCoproductRelations` in
   `Paper/BooleanAlgebra/Coproduct.lean` uses tagged symbols `Σ i, B i` and
   exactly the five within-factor equations for bottom, top, complement,
   meet, and join from Definition 2.16 on page 8. `BooleanCoproductData`
   records that presentation, the factor maps, generation, and the universal
   property; `booleanCoproduct` chooses its named existence witness. Thus
   this is the free product of countably many separate copies specified in
   Definition 7.5, with no unintended identification between copies.

10. **Relative intervals and completions.** `BooleanInterval b` in
    `Paper/BooleanAlgebra/Interval.lean` is Mathlib's `Set.Iic b`, with
    inherited order, finite meets and joins, bottom 0, top b, and the explicit
    complement `b ⊓ aᶜ`. This is Definition 2.7 on page 5, including the
    one-element interval below 0. `BooleanCompletionData` in `CompletionData.lean`
    is a complete Boolean carrier with an injective bounded lattice map
    having order-dense range, precisely Definition 6.1 on page 35.
    `insertionCompletion` chooses such data from
    `booleanCompletion_exists_unique` in `CompletionTheorem.lean`; its
    uniqueness property gives the unique isomorphism over the old algebra.
    Selection of a representative completion does not change the construction
    or its maps. None of these definitions leave their algebraic data as
    `sorry`: classical choice is applied to fully specified existence claims.

11. **One insertion.** `BooleanInsertionParameters` in
    `Paper/BooleanAlgebra/Insertion.lean` gives the old dense Boolean subalgebra,
    ccc complete carrier, nontrivial Knaster factor, specified generators,
    insertion element u, and a disjoint family of positive old dense pieces
    below u indexed by a subset of `ℕ`. `pieces_maximal` says every positive
    old dense element below u meets a chosen piece. This is equivalent to
    maximality of the disjoint family: a disjoint omitted positive element
    could otherwise be adjoined. Countable indexing allows finite families,
    and the empty family at u = 0. `insertionFactor` is the two-factor family
    indexed by `Bool`, namely C ↾u and G. For u ≠ 0, `booleanInsertion` uses
    `(C ↾¬u) × completion ((C ↾u) * G)`, with coordinatewise product operations,
    the old map c ↦ (c ∧ ¬u, c ∧ u) through the canonical maps, and inserted
    factor g ↦ (0,g) through its coproduct and completion maps. Its dense
    subalgebra is the `BooleanSubalgebra.closure` of the old dense image and
    all local pieces `a_n ∧ x`. For u = 0 it retains its input pair and the
    identity old map; the unused inserted map is constant zero. These match
    Definition 7.1 and formula (2) on page 43.

12. **The chain, including the corrected successor rule.** In
    `Paper/BooleanAlgebra/InsertionChain.lean`, `InsertionStage` records the
    complete carrier and designated dense subalgebra. `BooleanInsertion.toStage`
    repackages exactly the output pair. `InsertionChainIndex.zero` and `.succ`
    are the zero and successor indices of the ordinal copy; λ is an uncountable
    initial ordinal and hence a limit, so each earlier successor stays below λ.
    `stage_zero` identifies the initial pair. The chain maps are injective
    Boolean homomorphisms satisfying identity and composition and carrying
    earlier dense algebras into later ones. At a nonzero limit,
    `embedding_dense` and `limit_union` give both inclusions in the union
    equality of Definition 7.6. `stage_dense` and completeness make the limit
    carrier a completion of that union. Compatible embeddings allow nested
    copies, just as in the paper. `InsertionChainStep.stage_eq` identifies
    the successor output with `booleanInsertion parameters`, and `old_eq`
    identifies its adjacent map. The bare step record does not tie its
    independently stored `parameters.oldDense` or `parameters.generators`
    to the source conventions. Both equalities are now explicitly required
    at every stage by `hchain`. Consequently the quantified pair `(chain,hchain)`
    has exactly the successor rule of Definition 7.6. Neither equality is an
    additional restriction on a chain formed by that definition.

## Correction and edge cases

The previous defect allowed an idle successor to replace the old designated
dense algebra by a different dense subalgebra of the same complete carrier.
The first conjunct of `hchain` excludes this: when u = 0, `booleanInsertion`
returns `parameters.oldDense`, which is now the preceding stage's dense
algebra. At positive stages it also forces both the pieces and the old-image
generators to come from that preceding dense algebra. The second conjunct
forces the copied generators of Definition 7.5 at positive stages. No remaining
successor freedom changes the source construction: the maximal disjoint
family is a permitted choice in Definition 7.1.

The statement also covers the boundary cases required by the source:

- For uγ = 1, its final image is 1 and the complementary interval is the
  one-element algebra. The source test algebra is nontrivial, so there is
  no injective homomorphism into that interval.
- For uγ = 0, its final image is 0 and the complementary interval is the
  whole final algebra. The omitted insertion is idle, as the paper allows.
- The initial dense algebra may be finite or countably infinite. Neither
  an enumeration nor any extra atomlessness or nontriviality of C0 is assumed.
- Stage zero, all later stages below λ, and the final limit are included.
  Complement is taken after transport to the final algebra, and the stage
  maps preserve it. The interval's relative unit is its endpoint, so a map
  into that interval preserves the correct unit.
- All finite nodes, including the root, are present. There is no accidental
  extra ordering constraint on a finite node's last scalar, and no branch
  relation is imposed on a finite node.

## Verification and scope

`tools/lean_file.sh lean/.sandbox/w004/review-paper-7.21/ReviewChecks.lean`
passed in 1.4 seconds through the required compile-slot wrapper. The sandbox
file imports the target module and checks the current corrected declaration.
Its auxiliary proofs, without new axioms or `sorry`, verify complement
preservation by an order isomorphism, equivalence of embeddability under that
isomorphism across carrier universes, nonembedding of a nontrivial algebra
into the zero interval, and retention of the old pair at an idle insertion
when the corrected old-dense equality holds. These checks support the semantic
identifications and edge cases; they do not prove Proposition 7.21.

Only this review is delivered. No DAG node, shared Lean source, import, or
definition is changed. The current target
`Paper.treeAlgebra_not_embeddable_complementary_interval_of_sourceCompatible`
and the retained legacy declaration
`Paper.treeAlgebra_not_embeddable_complementary_interval` still have their
existing `sorry` proofs; this review introduces none.

Verdict: locked
