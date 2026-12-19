Review of target `paper-10.11`, declaration `Paper.finiteBranchRepresentations`
in `lean/Targets/FiniteBranchRepresentations.lean`, for task
`review-paper-10.11`, group `w012`.

The source is `literature/nonfree_tree_algebra_lecture.pdf`, printed page 69,
§10.3, Lemma 10.11; its proof is on printed page 70. The following transcribes
the statement word for word, with mathematical typography rendered in LaTeX:

> **Lemma 10.11 (Finite branch representations).** Let \(X\) and \(Y\) be test
> spaces and let \(\ast\) denote the one-point space.
>
> (i) \(\mathbb Z[Y](\ast)\) is the ordinary free abelian group on the points
> of \(Y\). Write \([y]\) for the generator corresponding to \(y\in Y\).
>
> (ii) If \(X\) is extremally disconnected, every map
> \(\varphi:\mathbb Z[X]\to\mathbb Z[Y]\) has a finite branch representation.
> For its branches \(f_a\) on a piece \(U\), the formula at points is
> \[
> \varphi[x]=\sum_a n_a[f_a(x)]\qquad(x\in U).
> \]
> Here \(\varphi[x]\) denotes the image of \([x]\) under the evaluation of
> \(\varphi\) at \(\ast\).

Definition 10.10 immediately above this lemma, also on page 69, specifies:

> **Definition 10.10 (Finite branch representation).** A map
> \(\varphi:\mathbb Z[X]\to\mathbb Z[Y]\) corresponds to a section of
> \(\mathbb Z[Y](X)\). A finite branch representation is a finite clopen
> partition of \(X\) together with a finite sum \(\sum_a n_a[f_a]\) on each
> piece \(U\), giving the restriction of this section. Here \(n_a\in\mathbb Z\)
> and \(f_a:U\to Y\) is continuous. We call \(f_a\) a branch, with domain
> \(U\) and coefficient \(n_a\).

The convention on page 68 says that clopen partition pieces are pairwise
disjoint, have union the whole space, and that empty pieces may be omitted.
The fixed site, free object, and brackets are Definitions 10.1–10.4 on
pages 65–67. Extremal disconnectedness is Definition 9.3 on page 64.

The reviewed Lean statement, in namespace `Paper`, is:

```lean
theorem finiteBranchRepresentations {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (X Y : TestSpaceCategory κ) :
    Function.Bijective (freeCondensedPointLift hκ Y) ∧
      (ExtremallyDisconnected X.obj →
        ∀ φ : freeCondensedAbelian hκ X ⟶ freeCondensedAbelian hκ Y,
          Nonempty (FiniteBranchRepresentation hκ φ) ∧
            ∀ (R : FiniteBranchRepresentation hκ φ) (i : Fin R.pieceCount)
              (x : (clopenTestSpace X (R.piece i)).obj),
              (freeCondensedPointEquiv hκ Y).symm
                  (φ.hom.app (op (pointTestSpace hκ))
                    (freeCondensedBracket hκ X (pointTestSpace hκ)
                      (testSpacePointMap hκ X x.val))) =
                ∑ a, R.coeff i a • FreeAbelianGroup.of ((R.branch i a).hom x))
```

Every source hypothesis and conclusion has the following counterpart.

| Source | Lean | Assessment |
| --- | --- | --- |
| The uncountable strong-limit cardinal fixed in Definition 10.1 | `{κ : Cardinal.{u}}`, `hκ : IsUncountableStrongLimit κ` | The standing site parameter is explicit. There is no added regularity or inaccessibility assumption. |
| `X` and `Y` are test spaces | `X Y : TestSpaceCategory κ` | Both are compact Hausdorff and have cardinality strictly below the same `κ`. Neither is assumed nonempty. |
| The one-point space `∗` | `pointTestSpace hκ` | This is a singleton in the original bounded site. |
| Part (i): the ordinary free abelian group on the points of `Y` | `Function.Bijective (freeCondensedPointLift hκ Y)` | This is bijectivity of a specified additive homomorphism from `FreeAbelianGroup Y.obj` to the actual sheaf value `Z[Y](∗)`, so it gives an additive isomorphism. |
| The specified generator `[y]` | `freeCondensedPointLift` sends `FreeAbelianGroup.of y` to `freeCondensedBracket ... (testSpacePointMap ... y)` | The identification preserves the paper's generators. An arbitrary set bijection would be insufficient; the definition here is the required canonical homomorphism. |
| Part (i) has no extremal-disconnectedness hypothesis | The first conjunct precedes the implication | The condition on `X` affects only part (ii). |
| Part (ii): `X` is extremally disconnected | `ExtremallyDisconnected X.obj → ...` | Only `X` is constrained, exactly as in the source. In particular no such condition is imposed on `Y`. |
| Every map `φ : Z[X] → Z[Y]` | `∀ φ : freeCondensedAbelian hκ X ⟶ freeCondensedAbelian hκ Y` | These are the actual abelian-sheaf morphisms, including all natural group homomorphisms, rather than only maps induced by continuous maps. |
| Has a finite branch representation | `Nonempty (FiniteBranchRepresentation hκ φ)` | All the partition, branch, coefficient, and section-equality data of Definition 10.10 must exist. |
| A piece `U` and point `x ∈ U` | `i : Fin R.pieceCount`, `x : (clopenTestSpace X (R.piece i)).obj` | The branch domain is the actual clopen subtype. `x.val` is its point in `X`. |
| `φ[x]` is evaluation of `φ` at `∗` on `[x]` | `φ.hom.app (op (pointTestSpace hκ))` applied to the bracket of `testSpacePointMap hκ X x.val` | This is exactly the indicated component and generator, with no evaluation at a different test object. |
| `∑ a, n_a [f_a(x)]` | `∑ a, R.coeff i a • FreeAbelianGroup.of ((R.branch i a).hom x)` | The summation is over the finite branch occurrences of the chosen piece; coefficients are arbitrary integers, and branches are evaluated at the same point. |
| Equality under the identification of part (i) | `(freeCondensedPointEquiv hκ Y).symm` applied to the left side | This transports the actual sheaf value to the ordinary free group using precisely the canonical map already specified in (i). |

The formula is stated for every representation `R`. This makes explicit the
source's phrase “For its branches ... on a piece”: Definition 10.10 requires
the whole-piece section equality for every representation, and restricting
that equality to a point gives the displayed formula for any such `R`.
Thus the universal quantifier adds no independent mathematical assertion
beyond the source's definition and formula. Conversely, the Lean statement
provides a representation and its formula, so it entails the source wording.

The following traces all the mathematical definitions in the statement to
their Mathlib implementations. These checks use the source declarations,
rather than their docstrings alone.

| Definition or notation | Implementation and comparison with the paper |
| --- | --- |
| `IsUncountableStrongLimit` (`Paper/SetTheory/StrongLimit.lean`) | Defined as `Cardinal.aleph0 < κ ∧ Cardinal.IsStrongLimit κ`. Mathlib's `Cardinal.IsStrongLimit` in `SetTheory/Cardinal/Order.lean` requires nonzeroness and `2 ^ μ < κ` for every `μ < κ`. Nonzeroness follows already from uncountability. This is precisely Definition 10.1. |
| `BoundedTestSpace`, `TestSpaceCategory` (`Paper/Topology/TestSpaceCategory.lean`) | `BoundedTestSpace κ` is the object property `fun U : CompHaus.{u} => Cardinal.mk U < κ`; `TestSpaceCategory κ` is its `ObjectProperty.FullSubcategory`. Mathlib `CompHaus` consists of compact Hausdorff spaces, and the full subcategory retains exactly their continuous maps and their usual composition. The bound is strict, and applies to spaces, not to the coefficient groups. |
| `IsCoveringFamily`, `coveringCoverage`, `generatedTopology` (`Paper/Topology/`) | A `Fintype` family `q j : Uj j ⟶ U` covers precisely when every point of `U` is `q j x` for some `j,x`. `coveringCoverage` consists exactly of the presieves `Presieve.ofArrows` of these families; the finite index type is in `Type`, which loses no finite family because it can be reindexed by `Fin n`. `generatedTopology` applies Mathlib `Coverage.toGrothendieck`. This encodes the finite jointly surjective covers of Definition 10.1, including the empty cover of the empty space. |
| Generated topology versus the paper's covering-family sheaf condition | The coverage's pullback refinement is the actual bounded fiber product. Mathlib `Presieve.isSheaf_coverage` identifies sheafhood for `Coverage.toGrothendieck` with the conditions on the generating covering presieves; `Presheaf.isSheaf_iff_isLimit_coverage` gives the category-valued version. Thus generation adds no extra sheaf condition beyond Definition 10.2. The project `sheafEqualizerCriterion` expresses the same matching-family equalizer using the two overlap projections. |
| `freePresheafFunctor`, `freePresheaf` (`Paper/CategoryTheory/FreeCondensed.lean`) | The functor is `uliftYoneda.{u+1} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free`. Mathlib `yoneda` has value `Hom(U,Y)` and restriction by precomposition; `uliftYoneda` merely applies `ULift`. Mathlib `AddCommGrpCat.free` has value `FreeAbelianGroup` and maps induced by the generator function. Hence the value is exactly the ordinary free group on continuous maps `U → Y`, up to the canonical universe lift of its generators, as in the presheaf `F_Y` preceding Definition 10.4. |
| `hasSheafifyAddCommGrp`, `freeCondensedFunctor`, `freeCondensedAbelian` | `hasSheafifyAddCommGrp` in `Paper/CategoryTheory/AbelianSheafification.lean` is proved by Mathlib instance inference. `freeCondensedFunctor` composes the preceding free-presheaf functor with `presheafToSheaf`; `freeCondensedAbelian hκ Y` is its value at `Y`. Mathlib `presheafToSheaf` is the left adjoint to the inclusion of sheaves into presheaves. Its adjunction is the universal property of Definition 10.3, so this is exactly `Z[Y] = F_Y^sh` of Definition 10.4, up to the unique isomorphism inherent in sheafification. |
| Sheaf category, `.obj`, `φ.hom`, `.app`, `op` | Mathlib `Sheaf J A` is the full subcategory of functors `Cᵒᵖ ⥤ A` satisfying `Presheaf.IsSheaf J`. Here `A = AddCommGrpCat.{u+1}`, the category of additive commutative groups and additive homomorphisms. Sheaf morphisms are therefore natural transformations of the underlying abelian presheaves, exactly Definition 10.2. `.app (op U)` is their component on sections over `U`; functorial `.map f.op` is contravariant restriction. `Opposite.op` records only this variance. |
| Coefficient universe | `ULift` on generator types and the group universe `u+1` serve to construct sheafification on the bounded site. The canonical equivalence `ULift A ≃ A` identifies the generator sets and therefore their free groups; it respects every restriction and bracket. These choices do not enlarge the test-space bound `κ`, constrain coefficient cardinalities to be below `κ`, or change the asserted isomorphisms or finite sums. All universe parameters of the target are general. |
| `freeCondensedBracket` (`Paper/CategoryTheory/FreeCondensed.lean`) | Defined by applying the component of Mathlib `toSheafify` to `FreeAbelianGroup.of (ULift.up f)`. `toSheafify` is the unit into the sheafification just used. This is the image of the formal generator for the continuous map `f`, exactly the notation `[f]` in Definition 10.4; it is not a pointwise surrogate for that section. |
| `pointTestSpace`, `testSpacePointMap` (`Paper/Topology/PointMaps.lean`) | The object is `CompHaus.of PUnit.{u+1}` with cardinality `1 < κ`, using the same `κ`; the arrow is `CompHausLike.const` at the given point. The proved `pointMap_bijective` identifies all arrows from this singleton to `Y` with the actual points of `Y`, including empty `Y`. Thus these are exactly `∗` and its point maps. |
| `FreeAbelianGroup`, `.of`, `.lift` | Mathlib `GroupTheory/FreeAbelianGroup.lean` defines the free abelian group as the additive form of the abelianization of the free group. `of` is its canonical generator and `lift` gives the unique additive homomorphism extending a function on generators, with `lift_apply_of`. This is the ordinary free abelian group in (i) and the ordinary generators in the formula. |
| `freeCondensedPointLift`, `freeCondensedPointEquiv` (`Paper/CategoryTheory/FreeCondensedPoint.lean`) | The lift is `FreeAbelianGroup.lift` of the actual point-bracket function. The equivalence is `AddEquiv.ofBijective` of that same homomorphism, using the named theorem `freeCondensedPointLift_bijective`; Mathlib's construction keeps that forward map, and `.symm` is its inverse. No alternative identification or unspecified group data is substituted. |
| `freeCondensedMapSection` (`Paper/CategoryTheory/FreeMapSection.lean`) | Defined literally as `φ.hom.app (op X) (freeCondensedBracket hκ X X (𝟙 X))`, namely `φ_X([id_X])`. The universal property after Definition 10.4 associates exactly this section to `φ`. The data definition needs no chosen inverse of the section correspondence. |
| `Clopens`, `clopenTestSpace`, `clopenTestSpaceι` | Mathlib `TopologicalSpace.Clopens` in `Topology/Sets/Closeds.lean` is a subset with a proof that it is both open and closed. `Paper/Topology/ClopenTestSpace.lean` packages its literal subtype with the induced topology as a `CompHaus` object; compactness follows from closedness, and `Cardinal.mk U ≤ Cardinal.mk X < κ` supplies its bound. The inclusion has underlying function `Subtype.val`. Consequently branches have exactly the domain `U` and restriction uses exactly its inclusion in `X`. |
| `FiniteBranchRepresentation` (`Paper/CategoryTheory/FiniteBranch.lean`) | The full structure is audited below. It is explicit data with its section-equality proof, rather than a predicate asserting the desired pointwise result. |
| `ExtremallyDisconnected` (`Mathlib/Topology/ExtremallyDisconnected.lean`) | Used directly, with its single field `open_closure : ∀ U, IsOpen U → IsOpen (closure U)`. This is exactly Definition 9.3. It includes no nonemptiness, compactness, separation, or projectivity assumption. |
| `Function.Bijective`, `Nonempty`, `Fin`, `ℤ`, `∑`, `•` | Bijectivity is injectivity and surjectivity of the underlying canonical additive homomorphism. `Nonempty` asserts existence of the specified data. `Fin n` provides arbitrary finite lists after reindexing; the sum is Mathlib's finite sum over that type. `•` is ordinary integer scalar multiplication in an additive group. These are the source's finiteness, integral coefficients, and integral sums. |

In particular, every field of `FiniteBranchRepresentation` matches
Definition 10.10:

| Field | Mathematical content |
| --- | --- |
| `pieceCount : ℕ`, `piece : Fin pieceCount → Clopens X.obj` | A finite indexed family of actual clopen subsets of `X`. |
| `disjoint` | `Pairwise` disjointness of the underlying subsets. Mathlib's set `Disjoint` means their intersection is empty. |
| `covers` | `(⋃ i, (piece i : Set X.obj)) = Set.univ`, so the pieces cover all of `X`. |
| `branchCount : Fin pieceCount → ℕ` | A separate finite number of branch occurrences on each piece. |
| `coeff : ∀ i, Fin (branchCount i) → ℤ` | Exactly the integral coefficients `n_a`, without a positivity or nonzero requirement. |
| `branch : ∀ i, Fin (branchCount i) → (clopenTestSpace X (piece i) ⟶ Y)` | Exactly the continuous maps `f_a : U → Y`; no injectivity, surjectivity, or distinctness condition is added. |
| `represents` | For each piece, restriction along `clopenTestSpaceι` of `freeCondensedMapSection hκ X Y φ` equals `∑ a, coeff i a • freeCondensedBracket ... (branch i a)` in the actual sheaf group of sections over the whole piece. This is the section-equality requirement in Definition 10.10, stronger than merely requiring equality at individual points and exactly what the paper asks for. |

Using `Fin n` for any finite indexing set and retaining branch occurrences,
rather than collecting equal branches, changes no available representation.
Empty pieces are allowed by the paper's convention. Arbitrary integer
coefficients and repeated maps are allowed by its finite-sum definition.
No representation field presupposes the existence or pointwise formula
being asserted by the target.

The edge cases also preserve the source meaning. For empty `X` the empty
partition is allowed and the point formula is vacuous. For empty `Y` the
ordinary free group is zero; there is no implicit choice of a point of `Y`.
A zero-branch piece has the empty sum zero and needs no branch map, even if
`Y` is empty. Empty pieces have no points at which a formula is required.
Zero, negative, or cancelling coefficients and repeated branches are all
retained. The formula is in the whole ordinary free abelian group, so it
does not assert that an individual branch contribution survives cancellation.

For independent verification, the sandbox file `ReviewCheck.lean` imports
the accepted target and checks its elaborated type, the forward and inverse
generator formulas, and an explicit empty-partition representation for any
morphism with empty source. It compiled successfully using only
`tools/lean_file.sh lean/.sandbox/w012/review-paper-10.11/ReviewCheck.lean`
(and hence `tools/compile_slot.py`), reporting 1.7 seconds. The empty-partition
construction does not invoke either part of Lemma 10.11. The inverse-generator
check uses the existing named bijectivity theorem, as does the definition of
the canonical inverse.

This is a semantic statement review, not a claim that all proofs are complete.
At this check, `#print axioms Paper.finiteBranchRepresentations` still reports
`sorryAx` in addition to the allowed standard axioms, through the postponed
helper proofs `Paper.freeCondensedPointLift_bijective` and
`Paper.finiteBranchRepresentation_exists_and_pointwise`. The target's own
body combines those named theorems. Neither `Paper.freeCondensedPointLift`
nor `Paper.FiniteBranchRepresentation` depends on `sorryAx`. The only
inverse data used here is constructed from the named bijectivity theorem,
as permitted by AGENTS.md §5; there is no hollow definition. No Lean source,
statement, definition, import, or DAG node is changed by this delivery.

There is no added hypothesis, omitted source hypothesis, weakened conclusion,
or mathematical difference in the definitions. The explicit bound, universe
lift, finite indexing, and canonical transport all preserve Lemma 10.11.

Verdict: locked
