# Semantic review of Theorem 10.18

Task: `review-paper-10.18`, group `w001`. Reviewed the current declaration
`Paper.exists_nonfree_compact_projective` in
`lean/Targets/NonfreeCompactProjective.lean`, including the definitions used
by its statement after the comparison-witness import change. This is a fresh
review of the accepted sources, not a reuse of the earlier review's verdict.

## Source and Lean statement

The supplied `literature/nonfree_tree_algebra_lecture.pdf`, printed page 74,
§10.6, states, word for word (with mathematical notation transcribed):

> **Theorem 10.18 (Main theorem).** There exists a nonzero compact projective condensed abelian group that is not isomorphic to \(\mathbb Z[X]\) for any extremally disconnected compact Hausdorff space \(X\).

I checked the rendered PDF page as well as the page-numbered extracted text.
The meanings of the terms are in Definitions 10.1--10.5, pages 65--67, and
the global construction is the paragraph beginning “The bounded categories
can now be combined” in §10.5, page 73. The theorem's proof explicitly uses
that global construction to exclude spaces above the initial size bound.

The current Lean statement is:

```lean
universe u
open CategoryTheory CategoryTheory.Limits
namespace Paper

theorem exists_nonfree_compact_projective :
    ∃ P : GlobalCondensedCategory.{u},
      ¬ IsZero P ∧ IsFinitelyPresentable.{u} P ∧ Projective P ∧
        ∀ X : Stonean.{u},
          ¬ Nonempty (P ≅ globalFreeCondensedAbelian (Stonean.toCompHaus.obj X))
```

The accepted theorem has a proof. The block above transcribes its type only.
`Challenge.lean` was still the bootstrap when inspected; writing and checking
the independent challenge is separate from this review of the target's type.

## Matching every hypothesis and conclusion

The paper has no theorem hypotheses. Lean adds no hypotheses: `u` is an
ambient universe parameter, and there are no cardinal-bound, retraction,
nonemptiness, or obstruction parameters in the theorem type.

| Paper | Lean | Meaning |
| --- | --- | --- |
| “There exists a ... condensed abelian group” | `∃ P : GlobalCondensedCategory.{u}` | An object of the global assembly of the bounded abelian-sheaf categories. |
| “nonzero” | `¬ IsZero P` | The object is not categorically zero. |
| “compact” | `IsFinitelyPresentable.{u} P` | Its covariant hom functor preserves filtered colimits of small diagrams, as in Definition 10.5. |
| “projective” | `Projective P` | Every arrow from `P` lifts along every categorical epimorphism. |
| “for any extremally disconnected compact Hausdorff space X” | `∀ X : Stonean.{u}` | Every such space in the ambient space universe, including the empty space; no fixed cardinal bound. |
| “not isomorphic to Z[X]” | `¬ Nonempty (P ≅ globalFreeCondensedAbelian (Stonean.toCompHaus.obj X))` | There is no categorical isomorphism to the actual global free object on that space. |

`Nonempty` converts the type of isomorphisms to their existence proposition;
its negation is exactly nonexistence of an isomorphism. The direction of the
displayed isomorphism is immaterial because isomorphisms have inverses. All
four claims concern the same existential object `P`.

## Definition trace down to Mathlib

### Bounded sites and abelian sheaves

`Paper.IsUncountableStrongLimit κ` in `Paper/SetTheory/StrongLimit.lean`
is `Cardinal.aleph0 < κ ∧ Cardinal.IsStrongLimit κ`. Mathlib's latter
predicate means that `κ` is nonzero and `2 ^ μ < κ` whenever `μ < κ`.
Its extra nonzeroness clause is already implied by uncountability. This
matches Definition 10.1 and adds no regularity or inaccessibility assumption.

`BoundedTestSpace κ` is exactly `Cardinal.mk U < κ` on `CompHaus.{u}`;
`TestSpaceCategory κ` is its Mathlib full subcategory. `CompHaus` bundles
the topology, compactness and Hausdorff property, with continuous maps as
arrows. Thus the objects and morphisms are precisely those on page 65.
The cardinal bound restricts spaces only, not values of a sheaf.

`IsCoveringFamily` says that each target point is the image of a point of
some member of a finite family. `coveringCoverage` uses exactly these
families, and `generatedTopology` applies Mathlib's
`Coverage.toGrothendieck`. Choosing finite index types in `Type` loses no
finite family, since it can be reindexed by a finite set. Empty families
are included. The pairwise overlaps in `TestSpaceOverlap.lean` are Mathlib's
compact-Hausdorff pullbacks: the closed subspaces of pairs with equal
images, with their two projections, as on page 66.

`GlobalBoundedAbelianGroups κ hκ` is
`Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}`.
Mathlib's `Sheaf` is the full subcategory of contravariant functors
satisfying `Presheaf.IsSheaf`; morphisms are natural transformations.
`AddCommGrpCat` consists of abelian groups and homomorphisms. The coverage
sheaf criterion, also recorded in the project as `sheafEqualizerCriterion`
and the coefficient-polymorphic `finiteCoverTypeSheafCriterion`, identifies
this condition with the unique-gluing/equalizer condition on all finite
jointly surjective covers in Definition 10.2. Passing to the generated
Grothendieck topology therefore changes neither the sheaves nor their maps.
In particular, the empty cover forces the group on the empty test space to
be zero.

The coefficient universe `u+1` is auxiliary: it permits the presheaf and
sheafification constructions over the category of spaces in `Type u`.
The paper explicitly permits a universe containing the sites in the proof
of Proposition 10.16, page 72. No inequality involving `κ` is imposed on
section groups. This bookkeeping is distinct from the universe `u` of small
diagram shapes and of the generator spaces in the target.

### Passage between bounds and the global category

The current `BoundedSiteComparisonWitness.lean` proves the existence of
one left adjoint `L`, one right adjoint `R`, their adjunction, and a natural
isomorphism of the whole underlying right-adjoint presheaf functor with
actual restriction along `boundedSiteInclusion`. The same `L` is full,
faithful, colimit-preserving, and preserves the free objects and split
kernels. In `BoundedSiteLargeAdjunction.lean`, `R` is explicitly restriction
and `L` is left Kan extension followed by sheafification. These are exactly
the data and universal properties of Proposition 10.16, pages 72--73.

`GlobalCondensedPresentation.lean` chooses all its extension, restriction,
adjunction and restriction-isomorphism data from that single certificate.
An object of `BoundedCondensedRepresentative` is a strong-limit bound and
an abelian sheaf there. An arrow from a smaller to a larger representative
is a natural transformation into the larger sheaf's restriction. Its
identity and composition are the actual componentwise ones. The transition
arrows are the extension-adjunction units, identified with actual
restriction by the specified natural isomorphism.

`GlobalCondensedCategory` is Mathlib's
`MorphismProperty.Localization globalCondensedTransitions`. Mathlib
constructs its arrows as finite paths of ordinary arrows and formal
inverses of transition arrows, quotiented by identity, composition and
inverse relations. Its object and morphism data are consequently concrete.
`globalCondensedCommonBoundMap_bijective` and `globalCondensedHomEquiv`
identify its hom-sets with bounded hom-sets at any common larger bound.
This is the global category specified on page 73: every object occurs at
some bound and maps are computed at any common larger bound. All
uncountable strong-limit cardinals in `Cardinal.{u}` are allowed; no greatest
or fixed bound is chosen. The construction is not an unexplained alias for
Mathlib's universe-indexed `CondensedAb`.

The review was reopened after references to the target comparison proof
were replaced by the independent certificate. The existential proposition
proved by `boundedSiteComparisonWitness_exists` is exactly that proved by
`boundedSite_comparison_sameFunctor`. Proof irrelevance identifies proofs
of this proposition, including under `Classical.choose`. Fresh sandbox
`rfl` checks confirm that `globalBoundedExtension` and
`globalBoundedRestriction` still equal their original choices from the
target certificate. The accompanying data are projections of that same
existential witness. Thus this change preserves the category, its
transition units, and all free-object choices; it adds no mathematical
assumption or new interpretation of the target.

### The global free object

In `FreeCondensed.lean`, `freePresheafFunctor` is lifted Yoneda followed
by Mathlib's `AddCommGrpCat.free`. Its value at `U` is the ordinary
`FreeAbelianGroup` on continuous maps `U → Y`; restriction precomposes
those maps. `ULift` merely represents the same generating set in the
coefficient universe and is canonically equivalent to it.
`freeCondensedFunctor` applies `presheafToSheaf`, the left adjoint to the
inclusion of sheaves, whose existence is provided by
`hasSheafifyAddCommGrp`. Hence `freeCondensedAbelian` is precisely the
sheafification of `F_Y` in Definition 10.4, not the unsheafified presheaf or
the free group on the underlying point set alone.

`GlobalFreeData.lean` chooses an uncountable strong-limit
`globalFreeBound X` strictly above `Cardinal.mk X`, then defines
`globalFreeObject X` as the image of that bounded free sheaf under
`globalCondensedInclusion`. `GlobalFreeCondensed.lean` defines
`globalFreeCondensedAbelian X` as this object's functor value.
`globalFreeCondensedIso` identifies it with the bounded free object at
every other admissible bound; `globalFreeCondensedAtBoundIso` gives the
natural identification. The functor's maps arise from bounded free maps
at a common bound. Consequently choosing a bound is auxiliary and the
result is exactly the global `Z[X]` used in the theorem.

### Mathlib predicates in the conclusion

`Stonean.{u}` is `CompHausLike (fun X ↦ ExtremallyDisconnected X)`.
Mathlib's `ExtremallyDisconnected` states that the closure of each open
subset is open, matching Definition 9.3 and the explanation following
Definition 10.5. `Stonean.toCompHaus` forgets only this extra property.
It imposes no nonemptiness or retraction condition.

`Limits.IsZero P` means that every hom-set from and to `P` has a unique
element. This is the invariant notion of a zero object; in the abelian
categories under consideration it is equivalent to being isomorphic to
the zero group. Its negation expresses the source's “nonzero” without
choosing a particular zero object.

`IsFinitelyPresentable.{u} P` abbreviates `IsCardinalPresentable` at
`aleph0`. Mathlib's
`isFinitelyPresentable_iff_preservesFilteredColimitsOfSize` identifies it
with `PreservesFilteredColimitsOfSize.{u,u} (coyoneda.obj (op P))`.
This means that `Hom(P,-)` carries colimit cocones for every filtered
`u`-small category to colimit cocones of sets, exactly the bijection in
Definition 10.5. Both the existence of a stage representative and eventual
equality of representatives are required. It is not merely preservation
of direct sums. The universe is explicit: it is the ambient small-diagram
universe from the global common-bound argument, not the larger universe
needed to store localization paths and coefficient groups. A `u`-small
family of bounds has a common larger bound by `FamilyStrongLimit.lean`.

`Projective P` in Mathlib requires, for all arrows `f : P ⟶ N` and
epimorphisms `e : M ⟶ N`, some `f'` with `f' ≫ e = f`.
Mathlib's `Epi` means that two arrows out of `N` agree whenever their
composites with `e` agree, exactly Definition 10.5. `Iso` consists of an
arrow and a two-sided inverse.
These predicates are evaluated in the global category, so bounded
compactness or bounded projectivity has not been substituted for the
global conclusion.

## Edge cases and verification

The final quantifier includes the empty Stonean space. The sandbox
constructs one as `Stonean.mkFinite (ULift.{u} Empty)`. The accepted
`globalFreeCondensed_isZero_of_isEmpty` proves that its free object is
zero. The sandbox also proves that an isomorphism from any `P` satisfying
`¬ IsZero P` to this free object is impossible, using `IsZero.of_iso`.
Thus the empty case is present and consistent. The witness cannot be
zero; compactness and projectivity alone would not exclude zero.

There is no upper bound on `X` other than its ambient universe: even a
space larger than the witness's initial bound has its own larger bound
and free object. No clopen obstruction, choice of retraction, or nonempty
space is an extra hypothesis of the target.

All fresh Lean checks are in the assigned sandbox:

```text
tools/lean_file.sh lean/.sandbox/w001/review-paper-10.18/ReviewChecks.lean
```

The final invocation exited 0 in 2.0 seconds, through the project's compile
slot gate; its transcript is `ReviewChecks.log` beside the scratch file.
It checks the complete target type, the compactness equivalence with its
explicit universes, the unrestricted `CompHaus` free-object input, the
empty Stonean case, and the two choice-preservation equalities above.
Universe printing confirms `IsFinitelyPresentable.{u}` and `Stonean.{u}`.
`#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound` for the target, the new comparison certificate,
`GlobalCondensedCategory`, and `globalFreeCondensedAbelian`.
There are no `sorry` expressions in the review experiments or delivered
payload. These observations are local checks, not a claim that the final
independent Challenge/comparator verification has been completed.

Key reviewed source SHA-256 values:

| Source under `lean/` | SHA-256 |
| --- | --- |
| `Targets/NonfreeCompactProjective.lean` | `67a8ad0595491bf14a2f54d738c8e97afc03f7fe4639e98a65a2c05e87de93fe` |
| `Paper/CategoryTheory/GlobalCondensedPresentation.lean` | `4a4c19063239066c54f2107f31fbc7cec2aa22c4a76bdb673356a1fe838dcec4` |
| `Paper/CategoryTheory/BoundedSiteComparisonWitness.lean` | `3666216259bbd0658096a898de6c8db8570865ce42a87ddac30d8119ee95b12a` |

No hypothesis or conclusion is added, omitted or weakened, and the traced
definitions retain the paper's meaning. This delivery changes only this
review report; no shared Lean source, DAG node, or target statement is edited.

Verdict: locked
