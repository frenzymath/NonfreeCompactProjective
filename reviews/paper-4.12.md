# Review of paper-4.12: Theorem 4.12 (The tree family)

Task: `review-paper-4.12`, stage 2, group `w031`.
Reviewed declaration: `Paper.tree_family` in `lean/Targets/TreeFamily.lean`.
Task statement-input version: `6075b22cb4fe80d5`.

The statement agrees with the paper. The review below checks the hypotheses,
each conclusion, and the definitions on which their meaning depends. It is a
review of the statement, not a certification that its postponed proof is finished.

## 1. Source statement, verbatim

Source: `literature/nonfree_tree_algebra_lecture.pdf`, printed page 28,
Theorem 4.12, in §4.3. The transcription below preserves the words and mathematical
content; line breaks and the placement of superscripts are normalized.

> **Theorem 4.12 (The tree family).** Given γ < λ, b < λ, and
> f : Iγ → <c Jγ, there are an infinite node η ∈ Iγ and ordinals
>
> max{b, θ} < β₀ < ν₀ < β₁ < ν₁ < · · ·, δ = supₙ<ω βₙ ∈ Sγ
>
> with the following properties.
>
> (i) For every n < ω, the entries of η ↾ n are below βₙ. The three scalars
> at level n of η lie strictly between βₙ and νₙ.
>
> (ii) For every n < ω, the three tuples f(Res⁽ᵐ⁾ₙ(η)), m < 3, have the same
> length and the same type over Jγ[βₙ]. All their entries lie in Jγ[νₙ].
>
> (iii) The cuts exhaust Jγ[δ], that is, Jγ[δ] = ⋃ₙ<ω Jγ[βₙ].

Here `<c Jγ` denotes the paper's left-superscript notation for tuples of length
strictly less than c. Its definition is on page 27. The fixed cardinal parameters
are on page 23, the family Sγ is from Lemma 4.9 on page 25, and Iγ and Jγ are
Definitions 4.10 and 4.11 on pages 26–27. The meaning of “type” is Definition 3.6,
page 13, in the language of Definition 3.5, page 12.

## 2. Lean statement

The following is the statement in the reviewed module, without its proof body.

```lean
universe u

namespace Paper

theorem tree_family (γ b : (Cardinals.lam.{u}).ord.ToType)
    (f : (stationaryTree γ).Node → ShortTuple.{u, u + 1} (omittedStationaryTree γ).Node) :
    ∃ (η : ℕ → Triple (Set.Iio (Cardinals.lam.{u}).ord))
      (hη : RawNode.branch η ∈ stationaryTree γ)
      (β ν : ℕ → Ordinal.{u}) (δ : (Cardinals.lam.{u}).ord.ToType),
      max (b : Ordinal.{u}) (Cardinals.theta.{u}).ord < β 0 ∧
      (∀ n : ℕ, β n < ν n ∧ ν n < β (n + 1)) ∧
      (δ : Ordinal.{u}) = sSup (Set.range β) ∧
      δ ∈ stationaryFamily γ ∧
      (∀ n : ℕ,
        (∀ j : ℕ, j < n → ∀ m : Fin 3, ((η j) m).val < β n) ∧
        (∀ m : Fin 3, β n < ((η n) m).val ∧ ((η n) m).val < ν n)) ∧
      (∀ n : ℕ,
        ∃ (ρ : Ordinal.{u}) (hρ : ρ < Cardinal.continuum.{u}.ord)
          (v : Fin 3 → ρ.ToType → (omittedStationaryTree γ).Node),
          (∀ m : Fin 3,
            f (Tree.Node.restrict (I := stationaryTree γ) ⟨RawNode.branch η, hη⟩ n m) =
              ⟨ρ, hρ, v m⟩) ∧
          (∀ m : Fin 3,
            Tree.qftpOver (v m) (omittedTreeCut γ (β n)) =
              Tree.qftpOver (v 0) (omittedTreeCut γ (β n))) ∧
          (∀ (m : Fin 3) (i : ρ.ToType), v m i ∈ omittedTreeCut γ (ν n))) ∧
      omittedTreeCut γ (δ : Ordinal.{u}) = ⋃ n : ℕ, omittedTreeCut γ (β n)

end Paper
```

## 3. Matching every hypothesis and conclusion

| Paper | Lean | Assessment |
| --- | --- | --- |
| γ < λ | `γ : Cardinals.lam.ord.ToType` | Exactly all ordinals below λ, by the order isomorphism `Ordinal.ToType.mk`. |
| b < λ | The same type for `b` | No relation between b and θ is assumed. |
| Arbitrary f : Iγ → <c Jγ | The sole function argument, on `(stationaryTree γ).Node`, returning `ShortTuple` of nodes of the omitted sum | No injectivity, continuity, support, shape, or other condition is imposed on f. |
| An infinite node η ∈ Iγ | `η : ℕ → Triple (Set.Iio λ.ord)` together with `hη : RawNode.branch η ∈ stationaryTree γ` | Precisely a branch of Iγ; no finite or root node can stand in for it. |
| Ordinals βₙ, νₙ for n < ω | `β ν : ℕ → Ordinal` | Natural numbers index exactly the levels below ω. |
| max{b,θ} < β₀ | The first strict inequality | Both lower bounds are present, with the same strictness. |
| β₀ < ν₀ < β₁ < ν₁ < · · · | `∀ n, β n < ν n ∧ ν n < β (n+1)` | Exactly the displayed alternating strict chain. |
| δ = supₙ<ω βₙ | `(δ : Ordinal) = sSup (Set.range β)` | The ordinal least upper bound of exactly those βₙ. |
| δ ∈ Sγ | `δ ∈ stationaryFamily γ` | Uses the same fixed family that selects branches of Iγ. |
| (i), every entry of η ↾ n is below βₙ | `∀ j < n, ∀ m : Fin 3, ((η j) m).val < β n` | A branch prefix consists of exactly its first n triples, and every scalar of each triple is tested. |
| (i), all three level-n scalars lie strictly between βₙ and νₙ | `∀ m, β n < ((η n) m).val ∧ ((η n) m).val < ν n` | All three scalars and both strict inequalities are present. Their ordering is already part of `Triple`. |
| (ii), the three tuples are f(Res⁽ᵐ⁾ₙ(η)) | Equality of each original `f (Tree.Node.restrict ... n m)` to `⟨ρ,hρ,v m⟩` | These are the original tuples, with their original ordered entries. |
| (ii), equal lengths | One existential ordinal ρ and three reconstructions with that ρ, separately at each n | No reindexing or permutation is allowed. The common length may depend on n, as in the paper. |
| (ii), the same type over Jγ[βₙ] | Equality of `Tree.qftpOver (v m) (omittedTreeCut γ (β n))` to the m=0 record for every m | Agreement with one reference tuple is equivalent to pairwise agreement of all three. The whole cut is the set of parameter names. |
| (ii), all their entries lie in Jγ[νₙ] | `∀ m i, v m i ∈ omittedTreeCut γ (ν n)` | Includes every position of every tuple. |
| (iii), Jγ[δ] = ⋃ₙ<ω Jγ[βₙ] | The final equality of sets | Equality, rather than just either inclusion, with precisely the original support cuts. |

The endpoint's bounded type does not add a hypothesis or strengthen the
conclusion: membership in Sγ already entails δ < λ. Conversely, using unrestricted
ordinal codomains for β and ν does not weaken the conclusion or invoke cuts
outside their source domain. The range of any natural-number-indexed ordinal
sequence is bounded above (`Ordinal.bddAbove_of_small`). Thus

`β n < ν n < β (n+1) ≤ sSup (Set.range β) = δ < λ`.

In particular all bounds used by the statement are below λ; every βₙ and νₙ is
strictly below δ. Also the βₙ increase and have supremum δ. The bounds in (i)
squeeze the supremum of all branch scalars to this same δ: every scalar is below
δ, while the level-n scalars exceed βₙ. Hence the branch in `hη` and the endpoint
in the conclusion refer to the same limiting ordinal, as intended in the paper.

## 4. Definition audit down to Mathlib

### Cardinal parameters, ordinals, and tuple positions

`Paper.Cardinals.c`, `theta`, and `lam` in
`Paper/SetTheory/Cardinals.lean` are respectively `Cardinal.continuum`,
`2 ^ Cardinal.continuum`, and `Order.succ theta` in the cardinal order.
Mathlib's `Cardinal.continuum` is definitionally `2 ^ Cardinal.aleph0`
(`SetTheory/Cardinal/Continuum.lean`). Cardinal exponentiation counts functions;
cardinal successor is the least strictly larger cardinal. Thus the constants
are exactly c, θ, λ of page 23, with no continuum hypothesis or arithmetic
identity assumed in the definitions. The separate spellings `Paper.theta` and
`Paper.lambda` in `CardinalParameters.lean` are definitionally equal to these
constants; both equalities were checked by `rfl` in the sandbox.

Mathlib's `Cardinal.ord` is the initial ordinal of the cardinal, as required by
Definition 3.2, pages 10–11. `Ordinal.ToType` is `Shrink (Set.Iio o)` with its
transported well-order. `Ordinal.ToType.mk : Set.Iio o ≃o o.ToType` and its inverse
show that bounded indices and tuple positions retain exactly their ordinal
values and order. The coercion to `Ordinal` uses that inverse, so none of the
target's ordinal inequalities compares arbitrary representatives.

`ShortTuple J` in `Paper/SetTheory/CardinalParameters.lean` is a structure with
an ordinal `length`, a proof `length < continuum.ord`, and a function
`length.ToType → J`. It is precisely the disjoint union of the ordered function
spaces in §4.3, page 27. It retains different ordinal lengths even if they have
the same cardinality. The canonical order-isomorphic domain represents the
same ordinal positions; it does not permit an arbitrary bijection of slots.
The bound is strictly less than c, and length zero, repetitions, and coincident
entries are all allowed. Proof irrelevance means `hρ` adds no tuple datum.

### Raw nodes, trees, and restrictions

`Paper/Tree/NodeData.lean`, `Restriction.lean`, and `Basic.lean` implement
Definition 3.3, page 11:

* `Scalar L` is the subtype of ordinals in L. Its `.val` forgets only membership.
* `Triple L` is Mathlib's `OrderEmbedding (Fin 3) (Scalar L)`. Since `Fin 3`
  has exactly the ordered positions 0, 1, 2 and the codomain is linearly ordered,
  this is precisely an ordered triple with a₀ < a₁ < a₂. It imposes no condition
  between different triples.
* `RawNode` has exactly the root, `terminal triples scalar`, and `branch triples`
  constructors. `List` represents a finite ordered list and `ℕ → Triple L`
  represents the sequence at every level below ω. Lengths are 0, the number of
  triples plus one, and `Ordinal.omega0`, respectively.
* `RawEntry = Option (Triple L ⊕ Scalar L)` marks missing positions and separates
  scalar and triple positions. `entry` and `rawPrefix` are the actual sequence
  observations. A branch prefix is the list of its first n triples; a finite
  prefix truncates at the node's end. These tags preserve, rather than identify,
  the scalar and triple cases.
* `RawNode.restrict` keeps the preceding triples and appends the selected scalar
  at a triple position. At a scalar or missing position it fixes the node. For
  a branch, it is exactly `terminal (List.ofFn ...) (η n m)`.
* `Tree` has the carrier set, root membership, and closure under all these total
  restrictions. `Tree.Node` is its membership subtype; `Tree.Node.restrict`
  applies the same raw restriction with its closure proof. Length, entries,
  and prefixes are inherited unchanged.

All node data are explicit; no data field in these definitions is a `sorry`.
Replacing sequence data by inductive constructors and membership subtypes adds
only shape information and proof fields, not a mathematical restriction.

### The stationary family and Iγ

In `Paper/Tree/Stationary.lean`, `stationaryFamily` fixes one family chosen from
the named `exists_disjoint_stationary_family` theorem. Its specification says
that each member is stationary in the bounded ambient order λ, its ordinals
satisfy θ < δ and `δ.cof = Cardinal.aleph0`, and distinct indices give disjoint
sets. The upper bound δ < λ is intrinsic to its element type. These are exactly
Lemma 4.9, page 25. Fixing one such family agrees with the paper's use of the
sets supplied there; neither coverage of the entire cofinality stratum nor any
extra assumption on γ is required.

The actual stationarity predicate here is Mathlib's `IsStationary` in
`SetTheory/Cardinal/Cofinality/Club.lean`: it meets every `IsClub` set.
`IsClub` consists of `DirSupClosed` and `IsCofinal`. On a linear order every
nonempty subset is directed, so the closure is exactly closure under nonempty
suprema that exist inside the ambient λ. Since this initial ordinal has no
largest element, cofinality is equivalent to strict unboundedness. This is
Definition 4.6, page 24. `Ordinal.cof` is the least cardinal size of a cofinal
subset, agreeing with Definition 4.2, page 22. These are predicates on the
bounded order, not stationarity in the entire type of ordinals. The additional
`Paper.IsClubIn` and related wrappers imported by the target do not replace
the predicates used in the actual family.

`stationarySuprema γ` takes the image of Sγ under the canonical ordinal
coercion. `supremumSelectedCarrier` in `Paper/Tree/SupremumSelected.lean`
contains every root and finite terminal node. A branch belongs exactly when
its level-n third scalar is below its level-(n+1) first scalar and `branchSup`
belongs to that image of Sγ. `branchSup` is the ordinal supremum of the range
of all scalars indexed by `ℕ × Fin 3`. Together with the ordering inside each
triple, these are precisely the inequalities and supremum test of Definition
4.10, page 26. Finite nodes remain unrestricted across different positions,
including when their last scalar is below an earlier scalar.

`stationaryTree γ` uses that explicit carrier. Its auxiliary validity theorem
supplies only root and restriction-closure proofs. Thus the membership proof
`hη` in the target expresses membership in the paper's Iγ, not membership in an
unspecified selected tree.

### The tagged sum Jγ, support, and cuts

The definitions in `Paper/Tree/TaggedSumData.lean`, `TaggedSumSupport.lean`,
`TaggedSumSupportShift.lean`, and `StationarySum.lean` agree with Definition
4.11, pages 26–27:

* `stationarySummands` uses exactly the already fixed `stationaryTree` at each
  ordinal tag, converting it by `Ordinal.ToType.mk`.
* `TaggedSum.shift` fixes the root. It translates a scalar-only terminal by
  `λ * ξ + a`. For a nonempty list of triples or a branch, it translates all
  three scalars of the first triple, and leaves the underlying ordinal values
  of all later coordinates unchanged. The operations here are Mathlib's
  **ordinal** multiplication and addition, in that order.
* `TaggedSum.labels` supplies an ambient label set containing original labels
  and the required blocks. Its extra possible labels create no extra nodes:
  `TaggedSum.carrier` is exactly the common root and the shifted nonroot
  members of the specified summands.
* `omittedTags γ` is `{ξ | ξ < λ ∧ ξ ≠ γ}`. `omittedStationaryTree γ` is the
  corresponding literal shifted sum with exactly one root. Thus it is Jγ,
  not an untagged union or a sum with separate roots.
* `RawNode.scalarSupport` lists every original scalar, including every entry
  of every triple. `TaggedSum.support` has empty root support and, for a
  represented nonroot node, the tag together with the unshifted scalar support.
  Its existential representation graph has exactly this meaning because
  disjoint ordinal blocks uniquely determine the tag and unshifted node.
  `support_shift` states this exact equality. No shifted first-coordinate
  ordinal replaces its original label in support.
* `omittedTreeSupport` specializes that same support to Jγ.
  `omittedTreeCut γ β` is `{w | omittedTreeSupport γ w ⊆ Set.Iio β}`,
  equivalently `∀ a ∈ support(w), a < β`. Hence the tag and every original
  scalar must fit **strictly** below β, and the root belongs to every cut.

The cut function is defined for arbitrary ordinal arguments, extending the
paper's domain β ≤ λ. As proved in §3 above, every argument used by this target
is below λ, so this extension changes nothing in its assertion. Packaging the
explicit carrier as a tree uses the named `TaggedSum.construction_validity`
theorem only for proof fields. Its remaining `sorry` is a proof obligation,
not unspecified carrier or support data.

### The tree language and quantifier-free type

`Paper/Tree/Language.lean` has exactly the symbols of Definition 3.5, page 12:
one nullary root, the unary restrictions indexed by `ℕ × Fin 3`, the finite
level predicates including level zero, the level-ω predicate, and the binary
initial-segment, equal-prefix, sibling-order, and successor predicates.
Equality is Mathlib's logical equality, not a different relation. The
interpretation uses the following exact tests:

| Source test | Lean interpretation |
| --- | --- |
| Levᵢ(v), i ≤ ω | Inherited length equals the finite ordinal i, or equals `Ordinal.omega0`. |
| v ⊴ w | `v.length ≤ w.length` and equality of their entries at every position below v's length. |
| Eqᵢ(v,w) | Equality of the two truncated `rawPrefix i` lists, including their lengths and scalar/triple tags. |
| v <₁ w | Equal finite positive lengths, equal prefixes before the terminal scalars, and a strict inequality of those scalars. This also compares different summands at length one. |
| Sucᵢ,ₘ(v,w) | Position i of w is an actual triple and v is its m-th restriction. Fixed points at scalar or missing positions are excluded. |

These interpretations are inherited by the actual shifted sum. In particular,
cross-block length-one comparisons are not erased by replacing Jγ with an
abstract disjoint union having a different order.

`Paper/Tree/QuantifierFreeType.lean` uses Mathlib's finite first-order syntax,
`Formula.IsQF`, and `Formula.Realize` (`ModelTheory/Syntax.lean`,
`Complexity.lean`, and `Semantics.lean`). Names are the disjoint sum of tuple
slots and parameter names. With this language every term is a slot, parameter,
or root followed by finitely many restrictions. Atomic formulas are logical
equality or one of precisely the interpreted predicates above.

Mathlib's quantifier-free formulas use falsum, atomic formulas, and implication.
This gives exactly the source's finite Boolean combinations: falsum is
`¬(o = o)` and implication is `¬φ ∨ ψ`; negation, conjunction, and disjunction
are conversely expressible in Mathlib and preserve `IsQF`. No quantifier
constructor is allowed by `IsQF`. This change of syntax therefore adds or drops
no semantic test, including with empty sets of names.

`Tree.QFType` is the set of these formulas, and `qftpWith params tuple` is the
set true under `Sum.elim tuple params`. Set equality records agreement on
every truth value, exactly Definition 3.6, page 13.
`qftpOver tuple P` takes the subtype P itself as the fixed parameter-name type
and interprets each name by its underlying node. Using fixed free names in
place of newly adjoined constant symbols has the same terms and evaluations.
Distinct names may have coincident values; slots and parameters are still
syntactically distinct. Every formula remains finite even for infinite tuples
or parameter sets. Consequently the target compares the complete specified
quantifier-free records over the whole cut, not just selected tests or a
smaller parameter list.

The other declared variants `qftp` and `qftpOverList` are not used by this
target. They introduce no hidden identification into `qftpOver`.

### Remaining notation

`Set.Iio`, membership, subset, image, range, union, and indexed union have their
usual extensional meanings. In particular membership in `⋃ n, cut (β n)` means
membership in some individual cut, rather than membership merely in its
closure. `sSup (Set.range β)` is Mathlib's ordinal least upper bound; its range
is small and nonempty, so no unbounded-set fallback is involved. `max`, strict
ordinal order, conjunctions, and the existential and universal quantifiers
have their ordinary meanings. Universe parameters only make the same
construction available in each universe; they add no mathematical hypothesis.

## 5. Independent checks and outcome

Read the source PDF directly via `pdftotext`, covering the defining passages
on pages 10–13 and 22–28. Compared the actual Lean definition bodies, not
only DAG summaries or docstrings, through the Mathlib APIs listed above.

The exact target module was copied into the assigned sandbox and compiled
with `tools/lean_file.sh`. It passed in 1.8 seconds, with only the expected
`Paper.tree_family` declaration-uses-`sorry` warning. A separate sandbox-only
`Checks.lean` passed in 1.7 seconds with no errors or warnings. It checked:

* definitional equality of the two cardinal-parameter spellings;
* both βₙ and νₙ are strictly below `sSup (Set.range β)` from the displayed chain;
* a `RawNode.branch` has length ω and its restriction at every n,m is exactly
  the prescribed prefix followed by the selected scalar, also at n = 0;
* agreement with the zeroth record is equivalent to all pairwise equalities;
* reconstruction equality retains the original tuple length;
* cut membership is exactly the strict original-support bound.

The empty prefix at n = 0 is vacuous. A zero tuple length has no entry positions
because Mathlib's `0.ToType` is empty; it is allowed, and its common type is
still evaluated with the same fixed parameter names. No distinctness of tuple
entries, finite length assumption, or bound comparing b to θ is present.

No hypothesis, conclusion, or definition differs in mathematical meaning from
the paper. No Lean source, DAG node, or other shared project file was changed
by this review. The target's existing postponed proof remains
`Paper.tree_family`; this review makes no claim that the final comparator or
axiom check has passed. There is no statement defect to repair.

Verdict: locked
