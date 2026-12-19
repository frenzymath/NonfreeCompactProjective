# Review of paper-4.19: Lemma 4.19

Reviewer: worker w014, task `review-paper-4.19`, stage 2, 2026-11-15.
Task input fingerprint: `8d28e841fc6566c6`.
Reviewed declaration: `Paper.adjoin_fixed_external_parameters` in
`lean/Targets/ExternalParameters.lean`.
Reviewed target-source SHA-256: `9358431ce773f54f4704130ea240b72e4b3c8a0078f61e021be66db6784b9231`.

This is an independent statement review. No target, dependency, DAG node, or
shared Lean file is changed. The correspondence below was checked against the
local paper and the actual definitions, rather than inferred from the target's
docstring or DAG description.

## Paper statement, word for word

Source: *A Nonfree Compact Projective Condensed Abelian Group — A construction
with trees and Boolean algebras*, `literature/nonfree_tree_algebra_lecture.pdf`,
printed/PDF page 33, Lemma 4.19. The proof continues on page 34. The following
transcription preserves the words and mathematical notation, with line breaks
and typography normalized. It was checked visually against PDF page 33 as well
as against `literature/nonfree_tree_algebra_lecture.txt`.

> **Lemma 4.19 (Adjoining fixed external parameters).** For the cuts in Theorem 4.12, fix a
> finite tuple w̄ of nodes of Jγ, with no assumption that they belong to Jγ[δ]. There is an
> integer N such that for every n ≥ N, every ordinal ρ, and any two tuples ū, ū′ ∈ Jγ[δ]^ρ with
> the same type over Jγ[βn], we have
>
> qftp(w̄, ū) = qftp(w̄, ū′).

The context being referenced is Theorem 4.12 on page 28, with proof on page 33:
γ < λ, b < λ, f : Iγ → <c Jγ, an infinite η ∈ Iγ, interleaving bounds
max{b, θ} < β0 < ν0 < β1 < ν1 < ···, and δ = sup_n βn ∈ Sγ;
(i) prefix and current-triple bounds, (ii) equal-length restriction tuples of
equal type over Jγ[βn], all in Jγ[νn], and (iii) exhaustion of Jγ[δ].
Definitions 3.3, 3.5, 3.6 and 4.10–4.11 determine all notions in the lemma.

## Lean statement

This is the source declaration's complete type, without its proof body.
The local universe and namespace commands are included for interpretation.

```lean
universe u v

namespace Paper

theorem adjoin_fixed_external_parameters
    (γ b : (Cardinals.lam.{u}).ord.ToType)
    (f : (stationaryTree γ).Node → ShortTuple.{u, u + 1} (omittedStationaryTree γ).Node)
    (η : ℕ → Triple (Set.Iio (Cardinals.lam.{u}).ord))
    (hη : RawNode.branch η ∈ stationaryTree γ)
    (β ν : ℕ → Ordinal.{u}) (δ : (Cardinals.lam.{u}).ord.ToType)
    (hfamily :
      max (b : Ordinal.{u}) (Cardinals.theta.{u}).ord < β 0 ∧
      (∀ n : ℕ, β n < ν n ∧ ν n < β (n + 1)) ∧
      (δ : Ordinal.{u}) = sSup (Set.range β) ∧
      δ ∈ stationaryFamily γ ∧
      (∀ n : ℕ,
        (∀ j : ℕ, j < n → ∀ m : Fin 3, ((η j) m).val < β n) ∧
        (∀ m : Fin 3, β n < ((η n) m).val ∧ ((η n) m).val < ν n)) ∧
      (∀ n : ℕ,
        ∃ (ρ : Ordinal.{u}) (hρ : ρ < Cardinal.continuum.{u}.ord)
          (t : Fin 3 → ρ.ToType → (omittedStationaryTree γ).Node),
          (∀ m : Fin 3,
            f (Tree.Node.restrict (I := stationaryTree γ) ⟨RawNode.branch η, hη⟩ n m) =
              ⟨ρ, hρ, t m⟩) ∧
          (∀ m : Fin 3,
            Tree.qftpOver (t m) (omittedTreeCut γ (β n)) =
              Tree.qftpOver (t 0) (omittedTreeCut γ (β n))) ∧
          (∀ (m : Fin 3) (i : ρ.ToType), t m i ∈ omittedTreeCut γ (ν n))) ∧
      omittedTreeCut γ (δ : Ordinal.{u}) = ⋃ n : ℕ, omittedTreeCut γ (β n))
    (k : ℕ) (w : Fin k → (omittedStationaryTree γ).Node) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (ρ : Ordinal.{v})
      (a a' : ρ.ToType → omittedTreeCut γ (δ : Ordinal.{u})),
      Tree.qftpOver (fun i ↦ (a i).val) (omittedTreeCut γ (β n)) =
        Tree.qftpOver (fun i ↦ (a' i).val) (omittedTreeCut γ (β n)) →
      Tree.qftp (Sum.elim w (fun i ↦ (a i).val)) =
        Tree.qftp (Sum.elim w (fun i ↦ (a' i).val))

end Paper
```

## Hypotheses and conclusion, clause by clause

| Paper | Lean counterpart and assessment |
|---|---|
| γ < λ and b < λ, in the Theorem 4.12 context | `γ b : (Cardinals.lam.{u}).ord.ToType`. The canonical order isomorphism with `Set.Iio lam.ord` gives exactly both strict bounds, without a further condition. |
| f : Iγ → <c Jγ | `f : (stationaryTree γ).Node → ShortTuple.{u, u + 1} (omittedStationaryTree γ).Node`. The length and ordered entries are retained. |
| Infinite η ∈ Iγ | `η : ℕ → Triple (Set.Iio lam.ord)` and `hη : RawNode.branch η ∈ stationaryTree γ`. The branch constructor has length ω, so no finite node can fill this role. |
| Ordinal sequences βn and νn | `β ν : ℕ → Ordinal.{u}`. The complete increasing chain is expressed by the first two conjuncts of `hfamily`. |
| max{b, θ} < β0 | Exactly `max (b : Ordinal.{u}) theta.ord < β 0`. |
| βn < νn < β(n+1) for every n | Exactly `∀ n, β n < ν n ∧ ν n < β (n + 1)`. This also makes β strictly increasing. |
| δ = sup_n βn ∈ Sγ, with δ < λ implicit in Sγ ⊆ λ | `δ : lam.ord.ToType`, `(δ : Ordinal.{u}) = sSup (Set.range β)`, and `δ ∈ stationaryFamily γ`. The explicit type bound on δ is already required by membership in Sγ in the paper. |
| Theorem 4.12(i), all labels in η ↾ n below βn | `∀ j, j < n → ∀ m : Fin 3, ((η j) m).val < β n`. The prefix of a branch has exactly those first n triples. |
| Theorem 4.12(i), three scalars at level n strictly between βn and νn | `∀ m : Fin 3, β n < ((η n) m).val ∧ ((η n) m).val < ν n`. Strict increase within the triple is already in `Triple`. |
| Theorem 4.12(ii), the three f-values have the same length | The common `ρ`, its bound `hρ`, functions `t : Fin 3 → ρ.ToType → Jγ`, and equalities `f (restrict ... n m) = ⟨ρ, hρ, t m⟩`. These reconstruct the full original tuples, including their ordinal length and every entry. |
| Theorem 4.12(ii), same type over Jγ[βn] | `∀ m, qftpOver (t m) (omittedTreeCut γ (β n)) = qftpOver (t 0) (...)`. Comparing each tuple with tuple 0 is equivalent to equality of all three types. |
| Theorem 4.12(ii), all entries in Jγ[νn] | The final universal membership clause on `t m i`. |
| Theorem 4.12(iii) | The last conjunct of `hfamily` is the literal equality `omittedTreeCut γ δ = ⋃ n, omittedTreeCut γ (β n)`. |
| “For the cuts in Theorem 4.12” | `hfamily` is exactly the conjunction returned by `Paper.tree_family`, with only its locally bound tuple-function name changed from `v` to `t`. The target universally quantifies the witnesses; it imposes no separate choice rule, construction algorithm, elementary-submodel condition, or additional geometric hypothesis. |
| A fixed finite tuple w̄ of nodes of Jγ | `k : ℕ` and `w : Fin k → (omittedStationaryTree γ).Node`. Finiteness is the number of external positions. Entries need not be finite nodes or distinct, and k may be zero. |
| “with no assumption that they belong to Jγ[δ]” | There is no cut-membership hypothesis on `w`; its codomain is the entire ambient tree Jγ. |
| “There is an integer N” | `∃ N : ℕ`. All levels n are natural numbers; replacing an integer threshold by its maximum with zero gives exactly the same eventual assertion. The source proof itself chooses a natural-number maximum, or zero for the empty union. |
| “for every n ≥ N” | `∀ n : ℕ, N ≤ n → ...`; the threshold level itself is included. |
| “every ordinal ρ” | `∀ ρ : Ordinal.{v}` with an independent arbitrary universe `v`. There is no bound by c, λ, k, or the length of an f-value. The hfamily length bound belongs only to f, not to these compared tuples. |
| Any two tuples ū, ū′ ∈ Jγ[δ]^ρ | `a a' : ρ.ToType → omittedTreeCut γ δ`. The codomain is the membership subtype of the endpoint cut. Applying `.val` includes each entry into Jγ. The ambient structure is used for all types. |
| Same type over Jγ[βn] | The implication hypothesis is equality of `Tree.qftpOver` of the included tuples over precisely this cut. It names every node of the cut. |
| qftp(w̄, ū) = qftp(w̄, ū′) | The conclusion is equality of the parameter-free `Tree.qftp` records on `Sum.elim w (fun i ↦ (a i).val)` and the analogous expression for a′. Both use the same full external tuple and preserve all other positions. |
| One threshold works for all later levels, lengths, and tuples | The order is `∀ w, ∃ N, ∀ n ≥ N, ∀ ρ, ∀ a a′, comparison → conclusion`. In particular N cannot depend on n, ρ, a, or a′. |

The references to all witnesses of Theorem 4.12 spell out the source's existing
context. They neither strengthen it nor limit the lemma to a special subset of
those witnesses. The proof actually needs fewer properties of this context, but
retaining the complete stated context does not change the source assertion.

## Definitions through to Mathlib

### Ordinals, cardinal parameters, and tuple lengths

`Paper.Cardinals.c`, `.theta`, and `.lam` in
`Paper/SetTheory/Cardinals.lean` are respectively `Cardinal.continuum`,
`2 ^ c`, and `Order.succ theta`. Mathlib's `Cardinal.continuum` is
`2 ^ Cardinal.aleph0` (`Mathlib/SetTheory/Cardinal/Continuum.lean`);
power counts functions, and the successor in the cardinal order is the least
strictly larger cardinal. `Cardinal.ord` is the least ordinal of the cardinal's
size (`Mathlib/SetTheory/Ordinal/Basic.lean`). These are exactly c, θ = 2^c,
and λ = θ⁺ after Definition 4.4 (page 23), interpreted as initial ordinals as
specified in Definition 3.2 (pages 10–11). Cardinal successor is not replaced
by ordinal successor. `Paper.theta` and `Paper.lambda` in the older
`CardinalParameters.lean` use the same definitions; these alternate names
introduce no different cardinal into this target.

Mathlib's `Ordinal` represents order types of well-orders, exactly Definition
3.2. `Ordinal.ToType` is an order-preserving small representative of the
ordinals below the given ordinal; `Ordinal.ToType.mk : Set.Iio o ≃o o.ToType`
and `Ordinal.type_toType` verify the correspondence. Coercing an element
recovers its underlying ordinal. Thus using `.ToType` for γ, b, δ and tuple
positions introduces no missing labels or positions. Universe parameters only
control the sizes in which these sets are represented. In particular the
independent universe of the compared length is not a cardinality restriction.

`ShortTuple` in `Paper/SetTheory/CardinalParameters.lean` has an ordinal
`length`, a proof `length < continuum.ord`, and `entries : length.ToType → J`.
This is the disjoint union of the function spaces J^ρ for ρ < c used in §4.3
(page 27); the function domain records the length even for empty functions.
The proof field carries no further data or requirement by proof irrelevance.
No unordered set of entries, quotient by permutations, or padding convention
has replaced the source tuples. The universal ρ in the target's conclusion
uses ordinary functions, with no `ShortTuple` wrapper.

`Fin k` is the standard ordered set of k positions. A function on it represents
exactly a finite ordered tuple, allowing repetitions. `Fin 3` has exactly the
three choices 0, 1, 2 of the source. `Sum.elim` interprets the left positions
by w and the right positions by a. The slot set `Fin k ⊕ ρ.ToType` is the
disjoint naming of the ordinal concatenation k + ρ: every external position
precedes every original position under that identification. The type language
does not inspect the order of the index type; it inspects named slots.
Relabeling formulas along this bijection gives exactly the formulas on the
ordinal concatenation, with the same truth values (Mathlib's
`Formula.realize_relabel`). This representation preserves order and
multiplicity and loses no test, including tests between two external slots.

### Nodes, restrictions, and trees

`Scalar L` is the subtype of ordinals in L, and `Triple L` is
`OrderEmbedding (Fin 3) (Scalar L)` in `Paper/Tree/NodeData.lean`. A triple is
therefore exactly three strictly increasing labels, as in Definition 3.3
(page 11); it imposes no comparison with labels in another triple.
`RawNode` has exactly the three source forms: `root`, `terminal` (a finite
`List` of triples followed by one scalar), and `branch` (an ℕ-indexed sequence
of triples). `RawEntry = Option (Triple L ⊕ Scalar L)` distinguishes a
triple, a scalar, and a missing position. The tags are a representation of
sequence shapes, not extra data the source can vary.

`RawNode.length` is 0, list length plus 1, or `Ordinal.omega0` respectively.
`RawNode.entry` reads the indicated triple or final scalar and returns `none`
only for a missing position. `RawNode.rawPrefix` truncates the finite list of
actual entries, or takes the first i triples of a branch. In particular a raw
prefix ending in a triple remains a list and is not promoted to a tree node.
These observations agree with Definition 3.3, including short nodes whose
whole sequence is retained by truncation.

`RawNode.restrict` in `Paper/Tree/Restriction.lean` replaces the indicated
triple by its selected scalar and drops later entries, retaining the earlier
triples. At a scalar or a missing position it fixes the entire node. It also
fixes the root. Its branch case keeps exactly the first i triples. This is the
source's total `Res_i^m`, with no extra partiality or out-of-range behavior.

`Tree` in `Paper/Tree/Basic.lean` consists of a raw-node carrier, root
membership, and closure under all these restrictions, exactly Definition
3.3. Its node type is the carrier subtype; its root and restriction operations
use the existing raw data and membership proofs. `Node.length`, `.entry`, and
`.rawPrefix` read the corresponding raw observations. The proof fields do not
restrict trees beyond the source's two axioms.

### The stationary trees Iγ

The source fixes any family from Lemma 4.9 (page 25). `stationaryFamily` in
`Paper/Tree/Stationary.lean` chooses once from the named
`exists_disjoint_stationary_family` theorem in
`Paper/SetTheory/DisjointStationary.lean`. Its specification is exactly λ
pairwise disjoint stationary subsets of ordinals below λ, all strictly above
θ and of cofinality ℵ₀. The index and member types both represent ordinals
below λ. The choice fixes data from an existence assertion, as the paper
does; it does not postulate an unspecified carrier or add an assumption to
the target. The existence theorem is proved in the reviewed source.

Here the actual stationarity predicate is Mathlib's `IsStationary` from
`Mathlib/SetTheory/Cardinal/Cofinality/Club.lean`, meaning intersection with
every `IsClub` set. `IsClub` means `DirSupClosed` and cofinal. In a linear
well-order every nonempty subset is directed, so `DirSupClosed` means closure
under precisely the nonempty suprema that remain in the ordinal. Since λ is
an infinite initial ordinal with no largest member, cofinality using ≤ is
equivalent to the source's strict unboundedness. Thus this is Definition 4.6
(page 24), not a different notion of stationarity. Mathlib's `Ordinal.cof`
is the least cardinality of a cofinal subset (via `Order.cof`); equality to
`Cardinal.aleph0` is exactly countable cofinality from Definition 4.2 and
Lemma 4.9. No exhaustion requirement on the stationary family is added.

`stationarySuprema` takes the image of the chosen set under the underlying
ordinal coercion. `branchSup` in `Paper/Tree/SupremumSelected.lean` is the
supremum of the set of all labels `(f n m).val`, indexed by ℕ × Fin 3.
`supremumSelectedCarrier` contains the root and every terminal node and
contains a branch exactly when its last scalar at n is below its first scalar
at n+1 and its label supremum is in that set. Together with the strict order
inside each `Triple`, this is exactly the four inequalities and supremum test
in Definition 4.10 (page 26). `stationaryTree` uses this explicit carrier;
its remaining fields are proofs of root membership and restriction closure.
All finite nodes are admitted, including those whose final scalar is below an
earlier scalar. No branch data or carrier is defined by `sorry`.

### The omitted tagged sum Jγ and its cuts

In `Paper/Tree/StationarySum.lean`, `omittedTags γ` is exactly
`{ξ | ξ < lam.ord ∧ ξ ≠ γ}`, namely λ minus {γ}. `stationarySummands` reads
the same Iξ for each such ordinal tag via `Ordinal.ToType.mk`.
`stationaryTaggedSum` specializes the generic `TaggedSum.tree`, and
`omittedStationaryTree` specializes it to these omitted tags.

The generic data in `Paper/Tree/TaggedSumData.lean` are literal ordinal-block
data. `TaggedSum.labels` contains the labels below λ and all used shifted
labels λ·ξ+a. `inclusion` preserves an original scalar; `blockEmbedding`
maps it to λ·ξ+a with ordinal multiplication and addition. `shift` fixes the
root, shifts a scalar-only terminal at its sole position, and otherwise shifts
all three labels of the first triple and leaves every later label unchanged.
`carrier` contains one common root and exactly the shifted nonroot nodes of
the chosen summands. `TaggedSum.tree` in `TaggedSumSupport.lean` packages
this explicit carrier using named proofs from `construction_validity` in
`TaggedSumValidity.lean`. These operations implement Definition 4.11
(pages 26–27) literally. There are no comparisons requiring consecutive
shifted triples to increase: the source does not impose that on tagged sums.

Using just the set of ordinal labels that can occur, rather than a larger
ambient set of ordinals, changes only subtype proofs. No language symbol
quantifies over labels or names an arbitrary ambient label, and the node
carrier is precisely the displayed union. Thus this choice has no effect on
the interpreted tree or its tuple types. The common root is deliberately
identified, while nonroot tag/node representations are unique by
`construction_validity`.

`RawNode.scalarSupport` is empty for the root, contains the final scalar and
every entry of each triple for terminals, and contains every triple entry for
branches. `TaggedSum.support` explicitly gives empty support for the root;
for a displayed nonroot node it uses exactly its tag and its unshifted scalar
support. Uniqueness of the displayed representation, also exposed by
`support_shift` in `TaggedSumSupportShift.lean`, prevents extra support from
an alternative tag. `stationarySumSupport` and `omittedTreeSupport` merely
specialize this definition; they introduce no new notion of support.

Finally `omittedTreeCut γ β` is
`{w | omittedTreeSupport γ w ⊆ Set.Iio β}`. Under the ordinal-as-set convention
in Definition 3.2, `supp(w) ⊆ β` in Definition 4.11 means exactly that every
support entry is strictly below β. The tag is included, shifted labels are
excluded in favor of original labels, equality to the bound excludes the
node, and the root belongs even at β = 0. The generic cut predicate is defined
also for bounds beyond λ; only source-allowed bounds occur here: δ < λ is
intrinsic to its type, and the interleaving and supremum clauses imply
βn < νn < β(n+1) < δ. The countable range in this ordinal supremum is small,
so `sSup (Set.range β)` is its genuine least upper bound.

### The tree language and quantifier-free types

`Paper/Tree/Language.lean` defines exactly the function and relation symbols
of Definition 3.5 (page 12). The following are their actual interpretations,
not merely their names.

| Source symbol | Lean interpretation |
|---|---|
| Root o | `Tree.FunctionSymbol.root`, interpreted by `I.root`. |
| Res_i^m | Unary `restrict i m`, interpreted by `Tree.Node.restrict`. |
| Lev_i for finite i | `finiteLevel i`, interpreted by equality of ordinal length with i. |
| Lev_ω | `omegaLevel`, interpreted by equality of length with `Ordinal.omega0`. |
| Equality of nodes/terms | Mathlib's logical equality constructor, interpreted by actual equality of their values. |
| v ⊴ w | `Node.IsInitialSegment`: length v ≤ length w and equality at each of v's positions. This includes the root and exactly matches the paragraph before Definition 3.5. |
| Eq_i(v,w) | `Node.EqualPrefix`: equality of the complete truncated raw lists, also when either node is shorter than i. |
| v <₁ w | `Node.SiblingLess`: common finite positive length n+1, equal prefixes of length n, and strictly increasing final scalars. |
| Suc_i,m(v,w) | `Node.IsSuccessor`: position i of w really is a triple and v equals its selected restriction. Thus scalar/missing-position fixed points do not satisfy a successor test. Argument order agrees with the paper. |

`Tree.languageStructure` evaluates each symbol by these operations. The
language contains no arbitrary ordinal constants or extra relation symbols
that could strengthen the type comparison. All interpretation data are
explicit definitions.

`Tree.QFFormula ι π` in `Paper/Tree/QuantifierFreeType.lean` is the subtype
of Mathlib `Tree.language.Formula (ι ⊕ π)` satisfying `IsQF`.
`Formula` has no bound variables initially; `IsQF` is inductively generated
by atomic equality, atomic relations, falsum, and implication, excluding the
quantifier constructor (`Mathlib/ModelTheory/Syntax.lean`, `Complexity.lean`).
Since the only nonconstant function symbols here are unary restrictions,
Mathlib's finite terms are exactly a name or root followed by finitely many
restrictions. Thus there is no hidden operation on tuples or extra term
syntax beyond Definition 3.6 (page 13).

Using falsum and implication instead of the source's and/or/not is an
inessential syntactic encoding: falsum is expressible as ¬(o = o), implication
as ¬φ or ψ, and conversely negation, conjunction, and disjunction are the
usual finite encodings. These translations preserve truth for every
assignment, so equality of records is equivalent in both presentations.
The `IsQF` subtype does not identify or omit any source Boolean test.

`Tree.QFType ι π` is the set of such formulas. `qftpWith params tuple`
contains exactly those realized by `Sum.elim tuple params` in the ambient
tree structure. Mathlib's `Realize` evaluates equality, relations and Boolean
connectives by their usual meanings (`Mathlib/ModelTheory/Semantics.lean`).
Set membership records truth and nonmembership records falsity, so equality
of sets is precisely equality of all truth values in Definition 3.6.

`qftpOver tuple P` sets the parameter-name type to the subtype P and
interprets each name by its underlying node. Fixed names as free variables
with a fixed assignment have exactly the same quantifier-free meaning as
constant names for those nodes. Slots and parameter names remain disjoint
even when their values coincide. Every member of P is named, with no finite
selection or restriction to atomic tests in the definition. `qftp` uses
`Empty` for parameter names; the designated root constant remains available.
Thus both sides of the conclusion compare the complete parameter-free joint
types, rather than just the original tuples or separate unary comparisons.
`qftpOverList`, finite-control lists, and the atomic-type theorems are used by
the intended proof, but do not redefine any type in this target statement.

All remaining constructions here are Mathlib/Lean's ordinary equality,
functions, `Set` subtypes, images, ranges, unions, strict initial segments,
finite lists, natural numbers, and order operations. Subtype proof fields
and canonical small representatives add no mathematical conditions.

## Edge cases and verification

The empty external tuple is admitted (`k = 0`); the source proof permits
N = 0. When ρ = 0, the two concatenations both consist only of the same fixed
external positions. Repeated external values retain separate positions.
Coincidence of a tuple entry with an external value or a named cut parameter
is allowed and its equality tests are retained. The root is admitted as an
external entry and as a tuple entry. Infinite branches of Jγ outside Jγ[δ]
are allowed as external parameters. Compared tuples can be infinite and can
have length at least c, since there is no length hypothesis in their binder.
There is no claim of a common threshold for an infinite external list.
No edge case changes the source's quantifiers or membership conditions.

The read-only sandbox file
`lean/.sandbox/w014/review-paper-4.19/ReviewCheck.lean` imports the accepted
module and checks the elaborated target and Mathlib's ordinal representation,
quantifier-free predicate, and formula-relabeling semantics. It passed
`tools/lean_file.sh` in 1.8 seconds with no errors. The elaborated type has the
quantifier order and ambient/cut distinctions recorded above. Its axiom print
is `[propext, sorryAx, Classical.choice, Quot.sound]`: the existing stage-2
target proof is still postponed. No Lean declarations, proofs, definitions,
imports, or proof placeholders were added or changed by this review. In
particular this semantic lock does not certify a completed proof or a final
comparator run.

There is no added hypothesis, dropped conclusion, weakened comparison,
incorrect cut, or differing definition in the reviewed statement. The
representation differences identified above preserve exactly its meaning.

Verdict: locked
