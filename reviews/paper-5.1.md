# Review of Proposition 5.1 (target `paper-5.1`)

## Source statement

The source is `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 5.1,
printed page 35. The notation is fixed immediately before it on printed page
34: for each `γ < λ`, `Eγ = BA(Iγ)` and `Jγ` is the tagged sum of all the
stationary trees other than `Iγ` (Definition 4.11).

> **Proposition 5.1 (Exclusion).** Let `C` have a dense subalgebra `A`. If `C`
> has an ordinary representation over `Jγ` that is finite on `A`, then there
> is no Boolean embedding `Eγ → C`.

The proof on page 35 says that Lemma 4.20 supplies the code-assignment
hypothesis of Proposition 3.29 for `I = Iγ` and `J = Jγ`, and then applies
Proposition 3.29. Thus the code-assignment property is a fixed consequence of
the Section 4 trees, rather than an additional hypothesis of Proposition 5.1.

## Lean statement

`Targets.TreeAlgebraExclusion` declares:

```lean
namespace Paper

universe u v w

theorem no_embedding_of_ordinaryRepresentation
    (γ : (Cardinals.lam.{u}).ord.ToType) (A : CodeAlphabet.{v})
    {C : Type w} [BooleanAlgebra C]
    (c : CodeRepresentation.Assignment (omittedStationaryTree γ) A C)
    (hc : CodeRepresentation.IsOrdinary c)
    (S : BooleanSubalgebra C) (hS : IsDenseSubalgebra S)
    (hfinite : CodeRepresentation.IsFiniteOnSubalgebra c S) :
    ¬ ∃ h : BoundedLatticeHom (stationaryTree γ).Algebra C,
      IsBooleanEmbedding h := by
  sorry

end Paper
```

The proof is intentionally postponed at stage 2. This review concerns the
elaborated proposition represented by the theorem type.

## Hypothesis and conclusion matching

| Paper | Lean | Assessment |
| --- | --- | --- |
| An index `γ < λ`, with the family `Iγ` fixed in Section 4 | `γ : (Cardinals.lam.{u}).ord.ToType` | `Ordinal.ToType` is the small ordered type of ordinals strictly below `Cardinals.lam`; it includes every allowed `γ` and excludes `λ` itself. The universe parameter is type-theoretic bookkeeping. |
| The fixed countable code alphabet from Definition 3.18 | `A : CodeAlphabet.{v}` | `CodeAlphabet` has an at-most-countable symbol type and a natural-number arity for each symbol, exactly the source code syntax. Making the fixed alphabet explicit permits the proposition to be instantiated with any such alphabet and adds no condition on `C`, `Iγ`, or `Jγ`. |
| A Boolean algebra `C` | `{C : Type w} [BooleanAlgebra C]` | This is precisely the ambient Boolean algebra structure used throughout Sections 2–5. No nontriviality, completeness, ccc, cardinality, or topology hypothesis is added. `w` is independent of the tree and alphabet universes. |
| An assignment of codes over `Jγ` to all elements of `C` | `c : CodeRepresentation.Assignment (omittedStationaryTree γ) A C` | `Assignment` is definitionally `C → Code A (omittedStationaryTree γ).Node`, so every element receives one finite or countable code over the omitted tagged sum. |
| The assignment is an ordinary representation over `Jγ` | `hc : CodeRepresentation.IsOrdinary c` | `IsOrdinary` quantifies all finite tuples of elements, compares tuples whose code shapes and joint parameter quantifier-free types agree, and transfers every equality of finite Boolean terms. This is Definition 3.22. |
| `A` is a dense subalgebra of `C` | `S : BooleanSubalgebra C`, `hS : IsDenseSubalgebra S` | `BooleanSubalgebra` is Mathlib’s inherited Boolean subalgebra. `IsDenseSubalgebra S` expands to: for every `⊥ < x` in `C`, some `a ∈ S` satisfies `⊥ < a ≤ x`. This is exactly Definition 3.28, including the allowed equality `a = x`. The name `S` avoids collision with the code alphabet parameter `A`. |
| The representation is finite on the dense subalgebra | `hfinite : CodeRepresentation.IsFiniteOnSubalgebra c S` | This expands to `∀ x, x ∈ S → (c x).IsFinite`; only codes of members of the dense subalgebra must be finite. Codes of other elements may be countable, as in the source. |
| No Boolean embedding `Eγ = BA(Iγ) → C` | `¬ ∃ h : BoundedLatticeHom (stationaryTree γ).Algebra C, IsBooleanEmbedding h` | `Tree.Algebra` is exactly the Boolean presentation `BA(Iγ)`, and `IsBooleanEmbedding` is injectivity of the displayed Boolean homomorphism. The existential negation is exactly “there is no Boolean embedding.” |

The source’s existential wording (“has an ordinary representation”) is
represented by supplying an arbitrary assignment `c` and its ordinary and
finiteness proofs as hypotheses. Since the conclusion is independent of which
witness is supplied, this is equivalent to the source implication and is the
form needed to apply the conditional exclusion proposition.

## Definition audit

### The two trees

`stationaryTree γ` is the Section 4.10 tree `Iγ`: it has the common root and
all finite terminal nodes, while an infinite node belongs exactly when its
successive triples increase and its scalar supremum lies in the selected
stationary set `Sγ`. The `stationaryFamily` chosen in
`Paper.Tree.Stationary` is the fixed disjoint stationary family from Lemma 4.9;
it is not an extra target hypothesis.

`omittedStationaryTree γ` is the Section 4.11 tagged sum `Jγ`. Its tag set is
`{ξ : Ordinal | ξ < λ ∧ ξ ≠ γ}`, and each retained tag uses the corresponding
`stationaryTree ξ`; the common root is shared by all summands. The ordinal-block
shift and the support data are the literal Definition 4.11 construction:
position zero is shifted by `λ * ξ + a` (all three entries when it is a triple),
while later positions retain their unshifted labels. Thus the assignment’s tree
is the sum of exactly the other stationary trees, not an arbitrary tree or the
full family including `Iγ`.

`(stationaryTree γ).Algebra` is the presentation with one generator for every
node and exactly the two relations from Definition 3.10 for each branch and
natural level:
`xη ∧ x(Res⁰_i η) = xη` and
`xη ∧ x(Res¹_i η) ∧ x(Res²_i η) = 0`. Finite nodes impose no such relations.
Consequently it is precisely `Eγ = BA(Iγ)` occurring in Proposition 5.1.

### Codes and ordinariness

`CodeAlphabet` uses Mathlib finite first-order terms for finite codes and the
separate `CountableCode` constructor for `Sup((τₙ,τ'ₙ)ₙ<ω)`. A finite code is
finite by construction; countable codes are not marked finite even if their
sequence happens to be constant. This matches Definition 3.18 and allows the
source’s countable codes outside the dense subalgebra.

`CodeTupleSimilarFin` is Definition 3.20 for a common finite tuple index: it
requires equality of the corresponding code shapes and equality of the
parameter-free quantifier-free types of the joint parameter lists. The tree
language has the root constant, all total restrictions, and the level, equality,
initial-segment, prefix, sibling-order, and successor tests of Definitions
3.5–3.6. Padding addresses in finite shapes are interpreted by the root, which
is already a named constant and adds no information. Thus the similarity used
by `IsOrdinary` is the source similarity relation.

`IsOrdinary c` uses `FiniteBooleanTerm n`, the finite syntax generated by
variables, `⊥`, `⊤`, complement, meet, and join on `Fin n` slots. Its biconditional
is exactly preservation of every Boolean equation between two similar code
tuples. Repeated tuple entries, empty tuples, constants, and arbitrary finite
terms are included, as in Definition 3.22.

### Density and homomorphisms

`IsDenseSubalgebra S` is the transparent specialization of
`Paper.IsOrderDense` to the carrier of `S`; its expanded formula is precisely
`∀ x, ⊥ < x → ∃ a ∈ S, ⊥ < a ∧ a ≤ x`. No strict inequality `a < x` or
nontriviality assumption is introduced.

Mathlib’s `BoundedLatticeHom` preserves `⊥`, `⊤`, meet, and join. Between
Boolean algebras it also preserves complements by uniqueness of Boolean
complements (`map_compl'`), so it is exactly the five-operation Boolean
homomorphism of Definition 2.5. `Paper.IsBooleanEmbedding` is
`Function.Injective` on that homomorphism, with no requirement to preserve
arbitrary joins. Therefore the final type excludes exactly Boolean embeddings,
including in the case of a trivial target algebra.

The independent universes for the index/tree labels, code alphabet, and target
algebra do not impose a mathematical size restriction; the source construction
can be represented in these universes. Every source hypothesis and every part
of the conclusion is present, and no hypothesis, conclusion, or definition is
added, dropped, or weakened.

Verdict: locked
