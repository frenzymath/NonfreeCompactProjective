# Review of Lemma 4.20 (Three similar successors)

Task: `review-paper-4.20`, stage 2, group `w005`.
Reviewed declaration: `Paper.three_similar_successors` in
`lean/Targets/ThreeSimilarSuccessors.lean`.
Task statement-input version: `0d0dfe80043f7fab`.

The statement agrees with the paper, including the definitions of the two
trees, codes, and similarity. This review changes no Lean declaration or DAG
node and does not certify that the target's postponed proof is complete.

## Source statement, word for word

Source: `literature/nonfree_tree_algebra_lecture.pdf`, printed page 34 (PDF
page 34), §4.6, Lemma 4.20. The supplied PDF page was inspected directly as
well as through the local text extraction. Only line breaks and mathematical
typesetting are normalized below.

> **Lemma 4.20 (Three similar successors).** Assign a code \(g(v)\) over
> \(J_\gamma\) to each node \(v\) of \(I_\gamma\), using finite codes on
> branches. There are a branch \(\eta\) and \(n<\omega\) such that the three
> pairs
>
> \[
> \bigl(g(\eta),g(\operatorname{Res}^{m}_{n}(\eta))\bigr),
> \qquad m=0,1,2,
> \]
>
> are similar.

The section's standing context is any \(\gamma<\lambda\), the cardinals
\(c=2^{\aleph_0}\), \(\theta=2^c\), \(\lambda=\theta^+\) fixed on page 23,
the family from Lemma 4.9 on page 25, and the trees of Definitions 4.10–4.11
on pages 26–27. The countable alphabet was fixed in Definition 3.18 on page
18. Shape, joint parameter list, and similarity are Definitions 3.19–3.20
on page 18; quantifier-free type is Definition 3.6 on page 13.

## Lean statement

The complete signature in the reviewed module, with its proof body omitted,
is:

```lean
universe u v

namespace Paper

theorem three_similar_successors
    (γ : (Cardinals.lam.{u}).ord.ToType)
    (A : CodeAlphabet.{v})
    (g : (stationaryTree γ).Node → Code A (omittedStationaryTree γ).Node)
    (hfinite : ∀ v : (stationaryTree γ).Node,
      v.length = Ordinal.omega0 → (g v).IsFinite) :
    ∃ (η : (stationaryTree γ).Node) (_ : η.length = Ordinal.omega0) (n : ℕ),
      ∀ m : Fin 3,
        CodeTupleSimilarFin
          (fun i : Fin 2 ↦
            if i = 0 then g η else g (Tree.Node.restrict η n 0))
          (fun i : Fin 2 ↦
            if i = 0 then g η else g (Tree.Node.restrict η n m))

end Paper
```

The elaborated declaration was checked in the assigned sandbox. There are
no additional implicit mathematical hypotheses; the implicit parameters of
the similarity predicate are determined by the displayed tree, alphabet,
and two positions.

## Every hypothesis and conclusion

| Paper | Lean counterpart | Assessment |
| --- | --- | --- |
| The standing index \(\gamma<\lambda\) | `γ : Cardinals.lam.ord.ToType` | Exactly the ordinals below the initial ordinal of the fixed successor cardinal. |
| The previously fixed countable alphabet with finite arities | `A : CodeAlphabet.{v}` | All such alphabets are allowed. Neither a finite alphabet nor specific Boolean operations are required. Making the fixed alphabet explicit expresses the source uniformly in that choice. |
| Assign a code to each node of \(I_\gamma\) | `g : (stationaryTree γ).Node → Code A ...` | An arbitrary function on all nodes, including the root and every finite node. No injectivity, compatibility with restriction, common shape, or support bound is assumed. |
| Codes over \(J_\gamma\) | `Code A (omittedStationaryTree γ).Node` | All node parameters belong to the tagged sum of exactly the other trees. There is no cut restriction on these parameters. |
| Using finite codes on branches | `hfinite : ∀ v, v.length = Ordinal.omega0 → (g v).IsFinite` | Length omega selects exactly the infinite branch constructor, and `IsFinite` selects exactly the finite syntax constructor. No finiteness condition is imposed on finite source nodes. |
| There are a branch \(\eta\) and \(n<\omega\) | `∃ (η : (stationaryTree γ).Node) (_ : η.length = Ordinal.omega0) (n : ℕ)` | Membership in the source tree is intrinsic to the node type. The equality requires an actual branch; `ℕ` supplies exactly the finite levels. Both witnesses depend on the entire assignment `g`. |
| First entry of every pair is \(g(\eta)\) | The `i = 0` branch of both `Fin 2` functions | The same branch code occupies the first position in every comparison. |
| Second entry is \(g(\operatorname{Res}^{m}_{n}(\eta))\) | The other branch of the second function | `Fin 2` has exactly positions zero and one. The restriction is taken at the one chosen level and the indicated choice. |
| The three pairs, \(m=0,1,2\), are similar | `∀ m : Fin 3, CodeTupleSimilarFin pair₀ pairₘ` | Shape equality and equality of type records make similarity reflexive, symmetric, and transitive. Comparing each pair with pair zero is equivalent to all three being similar. The `m = 0` instance is reflexive and adds no condition. |
| Same length, corresponding shapes, and parameter-free joint type | Fixed pair length `Fin 2`, followed by the two conjuncts of `CodeTupleSimilarFin` | The joint type includes tests between parameters from the two different codes, not just separate types of individual codes. No additional named parameters are present. |

The conclusion asks for one level, as in the paper; it does not claim the
property at every level. The cuts, auxiliary function, endpoint, and bounds
from Theorem 4.12 are proof tools and are not extra premises of this target.

## Definitions through to Mathlib

### Cardinal parameters and the fixed stationary family

In `Paper/SetTheory/Cardinals.lean`, `Cardinals.c` is Mathlib's
`Cardinal.continuum`, `theta` is `2 ^ c`, and `lam` is `Order.succ theta` in
the cardinal order. Mathlib defines continuum as `2 ^ Cardinal.aleph0`
(`SetTheory/Cardinal/Continuum.lean`). Cardinal power counts functions and
cardinal successor is the least strictly larger cardinal. `Cardinal.ord`
is the least ordinal of a cardinal's size (`SetTheory/Ordinal/Basic.lean`).
Thus the labels use exactly the initial ordinal of \(\theta^+\), without
replacing it by ordinal successor or imposing a continuum hypothesis.

Mathlib's `Ordinal.ToType` is the small representative `Shrink (Set.Iio o)`;
`Ordinal.ToType.mk : Set.Iio o ≃o o.ToType` and its inverse transport the
well-order and recover the underlying ordinal. Hence the bounded type for
the index represents every source index exactly once. Universe parameters
control representation sizes and do not impose an additional cardinal
bound on the mathematical objects.

`stationaryFamily` in `Paper/Tree/Stationary.lean` chooses once from
`exists_disjoint_stationary_family` in `Paper/SetTheory/DisjointStationary.lean`.
The existence statement supplies precisely a family indexed by all ordinals
below lambda, each member a stationary set of ordinals strictly above theta
and below lambda with cofinality aleph zero, and pairwise disjoint sets at
distinct indices. This is Lemma 4.9, page 25. It does not require the sets
to exhaust all ordinals of that cofinality. Choosing the fixed family from
the existence theorem agrees with the paper's fixing those sets; no carrier
data are given by `sorry`.

At the Mathlib boundary, `IsStationary` means meeting every `IsClub` set,
and `IsClub` means `DirSupClosed` and cofinal
(`SetTheory/Cardinal/Cofinality/Club.lean`). In a linear well-order every
nonempty subset is directed, so closure here is exactly closure under all
nonempty suprema that remain below lambda. Cofinality is unboundedness in
this initial ordinal, which has no last element. These are the precise
definitions in Definition 4.6, page 24. `Ordinal.cof`, via `Order.cof`,
is the least cardinality of a cofinal subset; equality to aleph zero is
the source's countable cofinality. `Pairwise` and `Disjoint` say exactly
that two distinct indices have no common member.

`stationarySuprema` takes the image of the chosen set under the underlying
ordinal map. It changes only the representative type and not the set of
allowed suprema.

### Nodes, restrictions, and the source tree

`Paper/Tree/NodeData.lean`, `Restriction.lean`, and `Basic.lean` implement
Definition 3.3, page 11.

| Definition | Meaning and comparison |
| --- | --- |
| `Scalar L` | The subtype of ordinals in the label set `L`. Membership proofs add no label data. |
| `Triple L` | Mathlib's order embedding `Fin 3 ↪o Scalar L`, exactly three labels in strictly increasing order. No comparison with another position is imposed. |
| `RawNode` | Exactly the root, a finite `List` of triples followed by one scalar, or an `ℕ`-indexed sequence of triples. These are all and only the three source forms. |
| `RawNode.length` | Zero, number of triples plus one, or `Ordinal.omega0`. Mathlib's `omega0` is the order type of the natural numbers, so equality to it holds exactly for branches. |
| `RawEntry`, `entry`, `rawPrefix` | `Option (Triple L ⊕ Scalar L)` distinguishes triple, scalar, and missing positions. Entry lookup and list truncation give the actual sequence observations, retaining all of a short node when the cutoff exceeds its length. A raw prefix ending in a triple stays a list, not an extra node form. |
| `RawNode.restrict` | At a triple position, retain the earlier triples and append the selected scalar. At a scalar or missing position, fix the node. A branch always restricts to its first `n` triples followed by scalar `m` of triple `n`. This is precisely the total source operation. |
| `Tree`, `Tree.Node`, `Tree.root`, `Tree.Node.restrict` | A carrier set containing the root and closed under all restrictions; its membership subtype and the induced root and restriction. No additional closure or richness requirement is added. The node observations read the raw data unchanged. |

In `Paper/Tree/SupremumSelected.lean`, `branchSup` is the ordinal supremum
of all labels indexed by `ℕ × Fin 3`. `supremumSelectedCarrier` includes
the root and every terminal node. A branch belongs just when the third
label at level `n` is below the first at `n+1` and its label supremum is in
the allowed set. The other inequalities in a triple are already intrinsic
to `Triple`. In `Stationary.lean`, `stationaryTree γ` uses this literal
carrier with `stationarySuprema γ`. Its additional fields prove tree
closure and root membership. It is exactly Definition 4.10, page 26:
all finite nodes remain available, including nodes with a final scalar
below an earlier label, and precisely the prescribed increasing infinite
branches are included. The ordinal supremum is taken over a small,
countable range and is the genuine least upper bound.

### The omitted tagged sum

`Paper/Tree/StationarySum.lean` defines `omittedTags γ` as the ordinals
strictly below lambda other than gamma. `stationarySummands` assigns to a
tag its `stationaryTree` using the same ordinal order isomorphism.
`stationaryTaggedSum` applies `TaggedSum.tree` to those summands, and
`omittedStationaryTree γ` specializes it to the omitted tags. Thus gamma
is the only omitted summand.

The data in `Paper/Tree/TaggedSumData.lean` are the literal construction
in Definition 4.11, pages 26–27. `labels` contains the original labels and
the shifted labels used in the chosen blocks. `inclusion` leaves an
unshifted ordinal unchanged; `blockEmbedding` sends it to
`lam * xi + a` with Mathlib's ordinal multiplication and addition.
`shift` fixes the root. It shifts a scalar-only node's scalar; otherwise
it shifts every label in the first triple and leaves later positions
unchanged. `carrier` consists of one common root and the shifted nonroot
nodes of the chosen summands. `TaggedSum.tree` in
`Paper/Tree/TaggedSumSupport.lean` packages that explicit carrier with
proofs from `construction_validity` in `TaggedSumValidity.lean`.
The nonroot tag and unshifted node are uniquely recoverable, as the
source requires. In particular common finite nodes of distinct summands
remain distinct after shifting, while their roots are identified.

The smaller ambient label set records exactly labels that can occur in
this construction. Using it instead of a larger set of ordinal labels
changes only membership proofs: the actual node carrier and label
comparisons are unchanged. No tree-language symbol quantifies over
ambient ordinal labels. There is no unintended global increase condition
on the shifted tree's consecutive positions. Support and cuts are used
in proof imports but do not occur in this target's statement or in the
carrier or language interpretation that gives it meaning.

### Finite and countable codes

`Paper/Codes/Basic.lean` implements Definition 3.18, page 18.
`CodeAlphabet` consists of the symbol type, its `Countable` witness, and
an arity in `ℕ` for each symbol. Mathlib's `Countable` means an injection
into `ℕ` (`Basic/Countable/Defs.lean`), exactly the paper's convention
from Definition 3.2; empty and finite alphabets are allowed.
`CodeAlphabet.language` has these prescribed function symbols and no
relations. Its arity subtype carries only the proof that a symbol has
the indicated arity.

`FiniteCode A J` is Mathlib's `FirstOrder.Language.Term J`
(`ModelTheory/Syntax.lean`). The `var` constructor is a node code, and
`func` applies a symbol to an ordered `Fin k` family of subterms.
`FiniteCode.node` and `.app` are exactly these constructors. The syntax
is finite and imposes no algebraic equations; arity zero gives a code
without node parameters. `CountableCode` records
`ℕ → FiniteCode A J × FiniteCode A J`, keeping the order of the pairs
and both members of each pair. This is exactly the separate `Sup`
syntax, whose components are finite codes, not further countable codes.
The two constructors of `Code` retain the distinction between the finite
and countable forms. `Code.IsFinite` is true exactly for `.finite`.
In particular a `Sup` expression remains a countable code even if it
has only finitely many distinct parameters, repeats its pairs, or has
no parameters at all. The source restriction is syntactic finiteness,
not finiteness of the set of nodes appearing.

### Shapes, occurrences, and the joint parameter tuple

`Paper/Codes/Shape.lean` implements Definition 3.19, page 18.
`FiniteCodeShape` replaces each node occurrence with `slot` and retains
every function symbol and ordered input position. `CountableCodeShape`
retains the natural-number sequence and its two ordered finite shapes;
`CodeShape` retains the finite/countable distinction. The `shape`
functions implement these replacements without identifying expressions.
Their `ParameterList` types and `parameterList` functions retain one
value for every slot recursively: argument by argument in finite codes,
and pair by pair with the first member before the second in countable
codes. Repeated occurrences remain separate positions. The nested
shape-indexed fillings are an encoding of the same ordered lists;
the shape determines their finite or omega length.

The target's actual comparison uses the canonical addresses in
`Paper/Codes/Similarity.lean`. `CodeShape.Address` is
`Nat × Bool × List Nat`. In a finite shape valid addresses have first
index zero and Boolean false, with the list recording the successive
argument positions down to a slot. For a countable shape the first
two fields select the pair index and its first or second member, and
the list selects a slot inside that finite expression. The recursive
`FiniteCodeShape.parameterAt`, `CountableCodeShape.parameterAt`, and
`CodeShape.parameterAt` return exactly that slot's value, or `none`
when no such slot exists. Each occurrence has one valid address,
including occurrences with the same node value.

`Code.parameterAt` substitutes the tree root for invalid addresses.
`Code.jointParameterValues` adds the code index, giving the joint tuple
on `Fin n × CodeShape.Address`. This representation has more named
positions than the paper's flattened list. It preserves its type
comparison for the following reasons:

1. Once corresponding shapes agree, precisely the same addresses are
   valid on both sides. Traversing their slots in the source reading
   order gives a fixed bijection from the actual flattened list
   positions to the valid code/address positions. It retains the
   order of the two codes and every occurrence within each code.
2. Renaming all slot variables along this fixed bijection preserves
   every formula and its truth value. The tree language does not test
   an ordering on the slot-name type itself. Mathlib's
   `Formula.realize_relabel` expresses this semantic invariance.
3. Every extra address has the root value on both sides, and the root
   already has a constant symbol in the language. Replace each extra
   slot name in a formula by that constant term to obtain a formula
   on the actual list with exactly the same truth value. Conversely
   every formula on the actual list is a formula on valid addresses.
   Term substitution and the Boolean operations preserve this
   correspondence, including when there are no actual slots.

Consequently equality of the padded address-indexed type records is
equivalent in both directions to equality of the paper's unpadded joint
type records. An actual root occurrence remains a valid, separately
named position; it is never discarded by value. This difference of
representation neither strengthens nor weakens similarity.

### Tree language, type, and similarity

`Paper/Tree/Language.lean` defines precisely Definition 3.5, page 12.
`Tree.FunctionSymbol` provides the root constant and the unary
restrictions for every finite level and choice in `Fin 3`.
`Tree.RelationSymbol` provides each finite level, the omega level,
initial segment, equal raw prefix at each finite level, sibling
order, and actual-triple successor. Logical equality is supplied by
Mathlib's first-order syntax.

The actual interpretations in `Tree.languageStructure` are:

| Source test | Lean interpretation |
| --- | --- |
| \(\operatorname{Lev}_i\), including omega | Equality of node length to the finite ordinal or `Ordinal.omega0`. |
| \(v\unlhd w\) | `Node.IsInitialSegment`: no greater length and equality at every position of `v`. |
| \(\operatorname{Eq}_i(v,w)\) | `Node.EqualPrefix`: equality of the complete truncated raw-prefix lists, including for short nodes. |
| \(v<_1 w\) | `Node.SiblingLess`: equal positive finite length, equal prefix before the terminal scalars, and strictly ordered terminal scalars. |
| \(\operatorname{Suc}_{i,m}(v,w)\) | `Node.IsSuccessor`: the second node has an actual triple at position `i`, and the first equals its chosen restriction. Scalar or missing-position fixed points do not count as successors. |

There are no ordinal-label constants or additional predicates. The root
and restrictions use the previously defined operations. Thus the names
of the language symbols and their interpretations both match the source.

`Paper/Tree/QuantifierFreeType.lean` uses Mathlib's finite `Term`,
`Formula`, `IsQF`, and `Realize` from
`ModelTheory/{Syntax,Complexity,Semantics}.lean`. `Tree.QFFormula ι π`
is the subtype of formulas on disjoint slot and parameter names
`ι ⊕ π` satisfying `IsQF`. The quantifier-free constructors are atomic
equality, atomic relations, falsum, and implication; there is no
quantifier constructor in `IsQF`. Falsum is expressible as negated
root equality and implication as negation followed by disjunction;
conversely falsum and implication express the source's finite and,
or, and not. These syntax choices therefore give precisely the same
Boolean tests. Since the only nonconstant tree functions are unary
restrictions, terms are exactly one initial name or root followed by
finitely many restrictions, as in Definition 3.6.

`Tree.QFType` is a set of these formulas. `qftpWith params tuple`
contains exactly the formulas realized in the tree by the specified
slot and parameter values. Mathlib's realization interprets equality,
relations, and Boolean operations by their usual meanings. Set
membership records truth and nonmembership records falsity, so set
equality is equality of all truth values. `Tree.qftp` uses `Empty`
for the parameter-name type; no additional nodes are named, while
the language's root constant remains available.

Finally, `CodeTupleSimilarFin` is the conjunction of pointwise shape
equality and equality of `Tree.qftp` on the two joint parameter-value
tuples. The common `Fin n` already enforces equal tuple length.
Together with the address correspondence above this is exactly all
three conditions of Definition 3.20. Tests relating parameters from
different codes, and equality of repeated parameters, are included.
The target uses `n = 2` in this predicate, independently of its
natural-number level variable.

All remaining ingredients are ordinary Mathlib/Lean sets, equality,
functions, subtypes, lists, sums, options, finite indices, and order
operations. Their proof fields impose only the membership and
increasing-triple conditions explicitly identified above. Every
definition supplying carrier, syntax, parameter, or interpretation
data in this audit is explicit; there is no hollow data definition.

## Edge cases and verification

The alphabet may be empty or finite and may contain nullary symbols.
Codes may have no parameters, contain the root in real slots, repeat
parameters, or use different shapes at different source nodes.
Finite source nodes may receive countable `Sup` codes, including ones
with infinitely many distinct parameters. Branches must receive finite
syntax even if a countable code would happen to use only one node.
None of these cases is silently excluded or misclassified. The
level `n = 0` is allowed. The restriction of a branch at any finite
level is an actual terminal node of the source tree. All three
restriction choices and both positions in each pair are retained.
The fixed branch code's parameters may be arbitrary nodes of the
whole omitted tree, with no endpoint-cut membership hypothesis.

The sandbox file
`lean/.sandbox/w005/review-paper-4.20/ReviewCheck.lean` imports the
accepted target and checks its elaborated signature, its actual
similarity and address definitions, the ordinal order isomorphism,
and Mathlib's relabeling and term-substitution semantics. It passed
`tools/lean_file.sh` in 1.3 seconds with exit status zero and no
errors, acquiring the required compile slot. Its axiom print for the
target was `[propext, sorryAx, Classical.choice, Quot.sound]`.
The reviewed target proof is still postponed; this statement lock
does not claim the final axiom criterion or comparator has passed.
No Lean files, imports, proof bodies, definitions, or proof
placeholders were changed or introduced by this review.

There is no added hypothesis, dropped conclusion, weakened
comparison, or differing mathematical definition in this version.

Verdict: locked
