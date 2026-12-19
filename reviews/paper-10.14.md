# Review of target paper-10.14

Reviewed declaration: `Paper.topologicalCriterion` in
`lean/Targets/TopologicalCriterion.lean`. Source:
`literature/nonfree_tree_algebra_lecture.pdf`, Theorem 10.14 on printed/PDF
page 70, its proof on page 71, and the definitions specified below. This is a
review of the statement and its definitions, rather than certification of its
postponed proof.

## Source statement, verbatim

The following transcribes the words of Theorem 10.14, p. 70, with the displayed
mathematics typeset in Markdown:

> **Theorem 10.14 (Topological criterion).** Suppose i : T → S and r : S → T satisfy
> Definition 10.13. Then
>
> P = ker(Z[r] : Z[S] → Z[T])
>
> is a nonzero compact projective condensed abelian group. It is not isomorphic to Z[X] for
> any extremally disconnected compact Hausdorff test space X at that bound.

The invoked definition on the same page reads:

> **Definition 10.13 (Retract and clopen obstruction).** Let S and T be nonempty extremally
> disconnected compact Hausdorff spaces. A continuous map r : S → T is a retraction if it has
> a continuous section i : T → S, meaning ri = id_T. The map i is injective by this identity. A
> continuous injection from a compact space into a Hausdorff space is a homeomorphism onto
> its closed image, so we identify T with that subspace of S. We will require two properties.
>
> (i) S ∖ T is dense in S, or equivalently T is nowhere dense in S, since T is closed.
>
> (ii) For nonempty clopens C ⊆ S and V ⊆ T with C ∩ T = ∅, there is no continuous
> surjection C → V.

The theorem inherits the fixed uncountable strong-limit cardinal κ from
Definition 10.1, p. 65. That definition makes test spaces compact Hausdorff
spaces of cardinality strictly less than κ. Definition 10.2, p. 66, defines
κ-condensed abelian groups as abelian sheaves for finite jointly surjective
covers. Definitions 10.3–10.4, p. 67, define sheafification and Z[Y].
Definition 10.5, p. 67, defines projectivity by lifting along categorical
epimorphisms and compactness by bijectivity of
`colim Hom(P, Mᵢ) → Hom(P, colim Mᵢ)` for every filtered diagram.

The split-kernel paragraph immediately before the theorem, p. 70, constructs
`π` with `jπ = id_M − sf` and `πj = id_P`. The first displayed equations in
the proof on p. 71 specialize these to
`πj = id_P` and `jπ = id_Z[S] − Z[i]Z[r]`. These explain the explicit splitting
conjunct in the Lean statement.

## Lean statement

```lean
theorem topologicalCriterion {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (S T : TestSpaceCategory κ)
    [ExtremallyDisconnected S.obj] [ExtremallyDisconnected T.obj]
    (i : T ⟶ S) (r : S ⟶ T)
    (h : RetractClopenObstruction
      (S := Stonean.of S.obj) (T := Stonean.of T.obj)
      (ConcreteCategory.hom (C := CompHaus) i.hom)
      (ConcreteCategory.hom (C := CompHaus) r.hom)) :
    let f := freeCondensedMap hκ r
    let P := kernel f
    ¬ IsZero P ∧ IsFinitelyPresentable.{u+1} P ∧ Projective P ∧
      (∃ π : freeCondensedAbelian hκ S ⟶ P,
        kernel.ι f ≫ π = 𝟙 P ∧
          π ≫ kernel.ι f =
            𝟙 (freeCondensedAbelian hκ S) - f ≫ freeCondensedMap hκ i) ∧
      ∀ X : TestSpaceCategory κ, ExtremallyDisconnected X.obj →
        ¬ Nonempty (P ≅ freeCondensedAbelian hκ X) := by
  sorry
```

## Hypothesis and conclusion correspondence

| Paper | Lean | Assessment |
| --- | --- | --- |
| A fixed uncountable strong-limit κ, Definition 10.1 | `{κ : Cardinal.{u}}` and `hκ : IsUncountableStrongLimit κ` | Both properties are explicit; regularity is not required. |
| Compact Hausdorff test spaces S and T at this bound | `S T : TestSpaceCategory κ` | Both spaces have cardinality strictly below the same κ. |
| S and T are extremally disconnected | The two `ExtremallyDisconnected` instances | Exactly the topological condition of Definition 9.3. |
| S and T are nonempty | `h.source_nonempty` and `h.target_nonempty` | Neither assumption is omitted. |
| Continuous maps i : T → S and r : S → T | `i : T ⟶ S` and `r : S ⟶ T` | Morphisms of this full subcategory are arbitrary continuous maps. |
| ri = id_T | `h.retract : Function.LeftInverse r i` on the underlying continuous maps | Pointwise `r (i t) = t`, hence exactly the section identity. |
| S ∖ T is dense, with T identified with i(T) | `h.dense_compl : Dense (Set.range i)ᶜ` | Uses the actual section image, not a different subset of S. |
| No continuous surjection from a nonempty clopen C disjoint from T onto a nonempty clopen V of T | `h.no_clopen_surjection` | Quantifies over all such C, V, and all continuous maps between their subspaces. It is not limited to restrictions of r. |
| P = ker(Z[r] : Z[S] → Z[T]) | `f := freeCondensedMap hκ r; P := kernel f` | The actual categorical kernel in the sheaf category at κ. |
| P is nonzero | `¬ IsZero P` | Excludes being a categorical zero object, the correct invariant meaning of nonzero. |
| P is compact | `IsFinitelyPresentable.{u+1} P` | Precisely preservation of filtered colimits by `Hom(P, −)`; see the universe check below. |
| P is projective | `Projective P` | Lifting along every categorical epimorphism, as in Definition 10.5. |
| The split-kernel identities on pp. 70–71 | The existential projection π and its two equations | Both identities use the canonical kernel inclusion. |
| No isomorphism P ≅ Z[X] for any extremally disconnected compact Hausdorff test space X at that bound | `∀ X : TestSpaceCategory κ, ExtremallyDisconnected X.obj → ¬ Nonempty (P ≅ freeCondensedAbelian hκ X)` | Includes every X at κ, including the empty space. It asserts nonexistence of an isomorphism, not merely failure of a selected map. |

There is no separate embedding hypothesis on i: continuity, compactness,
Hausdorffness and the left-inverse identity imply that i is a homeomorphism
onto its closed image, exactly as explained in Definition 10.13. Under that
homeomorphism, clopens V in the original T correspond to clopens of the
identified image i(T), and continuous surjections onto them correspond by
composition with the homeomorphism. Consequently the explicit use of the
original T in the Lean obstruction changes nothing.

For the splitting equations, write `j = kernel.ι f` and
`s = freeCondensedMap hκ i`. Lean composition `a ≫ b` means `b ∘ a`.
Thus `j ≫ π = 𝟙 P` means `πj = id_P`, and
`π ≫ j = 𝟙 − f ≫ s` means `jπ = id_Z[S] − Z[i]Z[r]`, with precisely the
paper's orientations. This extra displayed conjunct does not impose an
independent mathematical requirement: from `s ≫ f = 𝟙`, the kernel universal
property factors `𝟙 − f ≫ s` through j, and monicity of j gives `j ≫ π = 𝟙`.
It is therefore already a consequence of the hypotheses and records the
explicit assertion made by the paper, without changing the theorem's content.

## Definitions traced to Mathlib

1. **Cardinal bound.** `Paper.IsUncountableStrongLimit` in
   `Paper/SetTheory/StrongLimit.lean` is
   `Cardinal.aleph0 < κ ∧ Cardinal.IsStrongLimit κ`.
   In Mathlib `SetTheory/Cardinal/Order.lean`, `IsStrongLimit` requires
   nonzeroness and `2 ^ μ < κ` for every `μ < κ`. Nonzeroness is redundant
   given uncountability. This matches Definition 10.1 without adding regularity
   or requiring κ to be inaccessible.

2. **Test spaces and continuous maps.** `Paper.BoundedTestSpace κ U` in
   `Paper/Topology/TestSpaceCategory.lean` is `Cardinal.mk U < κ`.
   `TestSpaceCategory κ` is the corresponding Mathlib
   `ObjectProperty.FullSubcategory` of `CompHaus.{u}`. Mathlib's
   `Topology/Category/CompHaus/Basic.lean` defines `CompHaus` through
   `CompHausLike`, carrying a topological space, compactness and Hausdorffness;
   its morphisms are bundled continuous maps. Full-subcategory objects add
   only a proof of the strict bound, and their morphisms inherit all the maps
   of `CompHaus`. Passing from `i` to `i.hom` and then applying
   `ConcreteCategory.hom` merely extracts that continuous map. This is exactly
   Definition 10.1, not a restriction to profinite or extremally disconnected
   objects throughout the site.

3. **Extremal disconnectedness and Stonean bundling.** In Mathlib
   `Topology/ExtremallyDisconnected.lean`, `ExtremallyDisconnected` means
   `∀ U, IsOpen U → IsOpen (closure U)`, exactly Definition 9.3, p. 64.
   `Stonean` in `Topology/Category/Stonean/Basic.lean` bundles compact Hausdorff
   spaces with this property. `Stonean.of S.obj` has the same points and
   topology as S; it adds no nonemptiness or other hypothesis.

4. **The obstruction.** `Paper.RetractClopenObstruction` in
   `Paper/Topology/RetractClopenObstruction.lean` is a Prop-valued structure
   consisting of the five conditions matched above. `Nonempty` is existence
   of a point; `Function.LeftInverse` is the section identity; `Set.range` and
   complement give S ∖ i(T); Mathlib `Dense` is equivalent to meeting every
   nonempty open subset, as in Definition 10.6, pp. 67–68. `IsClopen` means
   open and closed, `C.Nonempty` means existence of a point in C, and
   `Disjoint C (Set.range i)` means their intersection is empty. The type
   `C(C, V)` is Mathlib `ContinuousMap` between the two subtype spaces with
   their induced topologies, and `Function.Surjective` requires every point
   of V to have a preimage. These are the literal conditions of Definition
   10.13. No hypothesis about the maps' behavior away from C or V is added.

5. **Covers, generated topology, and the sheaf category.**
   `Paper.IsCoveringFamily` in `Paper/Topology/CoveringFamily.lean` is the
   pointwise condition `∀ u, ∃ j, ∃ x, q j x = u` for a finite index type.
   `Paper.coveringCoverage` in `Paper/Topology/CoveringCoverage.lean` takes
   exactly the presieves `Presieve.ofArrows Uj q` of these families.
   Its `J : Type` indexing loses no finite family: any finite index type can
   be reindexed by a finite type in that universe. The empty finite family
   remains present and covers precisely the empty target.
   Pullbacks used in the coverage are the compact Hausdorff spaces of pairs
   with equal images, built in `Paper/Topology/TestSpaceOverlap.lean` from
   Mathlib `CompHausLike.pullback`. Their size proofs use the product bound
   and supply no unspecified point or topology data. These are the overlaps
   in Definition 10.1 and its continuation on p. 66.

   `Paper.generatedTopology` in `Paper/Topology/GeneratedTopology.lean`
   applies Mathlib `Coverage.toGrothendieck`. Mathlib's
   `Presieve.isSheaf_coverage` identifies sheafhood for this topology with
   compatible-family gluing for the original covering presieves. Therefore
   the generated topology neither adds an independent gluing requirement
   nor loses the finite-cover condition. Mathlib `Sheaf` in
   `CategoryTheory/Sites/Sheaf.lean` is the full subcategory of functors
   `Cᵒᵖ ⥤ A` satisfying `Presheaf.IsSheaf`. The opposite category gives
   contravariant restriction, and fullness gives exactly natural
   transformations as morphisms. For abelian-group values the hom-valued
   definition of `Presheaf.IsSheaf` is equivalent to the usual equalizer
   condition of Definition 10.2. In particular the empty cover forces the
   value at the empty space to be the zero group.

6. **Free condensed objects and their induced maps.** In
   `Paper/CategoryTheory/FreeCondensed.lean`, `freePresheafFunctor` is
   `uliftYoneda.{u+1}` followed by pointwise `AddCommGrpCat.free`.
   Mathlib `CategoryTheory/Yoneda.lean` makes its value at U the set
   `ULift (U ⟶ Y)`; `Equiv.ulift` identifies this set with the continuous
   maps U → Y. Mathlib `Algebra/Category/Grp/Adjunctions.lean` defines
   `AddCommGrpCat.free.obj α` as `FreeAbelianGroup α` and maps generators
   along functions. Thus the presheaf value is exactly the ordinary free
   abelian group on continuous maps, and restriction is precomposition,
   as for F_Y on p. 66. The lift adds no generators.

   `freeCondensedFunctor hκ` composes that presheaf functor with Mathlib
   `presheafToSheaf`. In `CategoryTheory/Sites/Sheafification.lean`, this is
   the left adjoint of the full inclusion of sheaves into presheaves, hence
   has exactly the universal property in Definition 10.3. The instance
   supplied by `Paper.hasSheafifyAddCommGrp` is proved by Mathlib instances.
   `freeCondensedAbelian hκ Y` is its object at Y, and
   `freeCondensedMap hκ r` is its map at r. Therefore these are the paper's
   Z[Y] and Z[r], with generators sent by postcomposition as in Definition
   10.4, rather than an ordinary free abelian group substituted for a sheaf.
   The bracket declaration is not used in the target type.

   These particular free objects live in
   `Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}`.
   The auxiliary coefficient universe is explicit in this construction;
   the test-space universe and bound κ are unchanged. `AddCommGrpCat`
   means arbitrary bundled abelian groups in that coefficient universe,
   with additive homomorphisms. In particular their cardinalities are not
   constrained to be below κ. The aliases `AbelianPresheaf` and
   `CondensedAbelianCategory` also describe the site with coefficients in u,
   but the target uses the displayed category with coefficients in u+1
   directly. This is the same sheaf construction in a sufficiently large
   coefficient universe, not an identification with an unbounded condensed
   site or an enlargement of κ.

7. **Kernel and additive categorical operations.** Mathlib
   `CategoryTheory/Limits/Shapes/Kernels.lean` defines `kernel f` to be the
   equalizer of f and the zero morphism, and `kernel.ι f` to be its inclusion.
   This is the categorical kernel of the source. Limits of these sheaves
   exist because abelian groups have limits and sheafhood is closed under
   them, so there is no additional `HasKernel` hypothesis. Identity and
   composition are inherited from the sheaf category; subtraction is
   subtraction in the abelian group of natural transformations. Thus the
   displayed projector equations use the actual abelian-sheaf operations.

8. **Nonzero, projective, compact, and isomorphism.** Mathlib `IsZero` in
   `CategoryTheory/Limits/Shapes/ZeroObjects.lean` characterizes a zero
   object by uniqueness of maps to and from every object. Its negation is
   precisely the invariant meaning of P ≠ 0 here. Mathlib `Projective` in
   `CategoryTheory/Preadditive/Projective/Basic.lean` requires, for every
   `f : P ⟶ N` and every `e : M ⟶ N` with `Epi e`, a lift `f'` with
   `f' ≫ e = f`. Mathlib `Epi` is right cancellation, the definition of
   epimorphism given in Definition 10.5; it is not pointwise surjectivity.

   In `CategoryTheory/Presentable/Finite.lean`, `IsFinitelyPresentable`
   abbreviates ℵ₀-presentability. The theorem
   `isFinitelyPresentable_iff_preservesFilteredColimits` identifies it with
   preservation of filtered colimits by `coyoneda.obj (op P)`, namely
   `Hom(P, −)`. The target's diagram universe u+1 equals the hom universe of
   this sheaf category, as confirmed by elaboration, so this is the full
   `PreservesFilteredColimits` predicate, rather than a test on an
   accidentally smaller diagram universe. Filtered colimits in this size
   exist: form them in abelian presheaves and sheafify using the left
   adjoint above. In sets, preservation is exactly bijectivity of the
   canonical comparison map, including both its injectivity and
   surjectivity. This is the compactness of Definition 10.5, with no
   replacement by preservation of finite coproducts or directed unions.

   Finally Mathlib `Iso` carries an arrow, an inverse, and both inverse
   equations. `¬ Nonempty (P ≅ Z[X])` therefore says that no isomorphism
   exists. The orientation of an isomorphism does not affect existence.

## Edge cases and validation

The two nonemptiness assumptions are retained, and the hypotheses exclude the
identity retraction: its complement is empty and cannot be dense in nonempty S.
If T were empty while S were nonempty, no map S → T would exist; the target
nevertheless retains the paper's explicit nonemptiness of T. Empty X remains
in the universal nonfreeness conclusion. Empty C or V does not create an
unintended obstruction because both are explicitly required nonempty.
No conclusion at a larger cardinal bound is asserted; comparison of size
bounds belongs to the later theorem in the paper.

The source quotation was checked against text extracted directly from PDF
page 70. The sandbox file `Inspect.lean` was compiled successfully using
`tools/lean_file.sh` (1.7 seconds). It prints the target's elaborated type,
checks by definitional equality that the raw free presheaf at U is
`FreeAbelianGroup (ULift (U ⟶ Y))`, and checks the filtered-colimit
characterization for an arbitrary object of this exact sheaf category.
`#print axioms` for `Paper.hasSheafifyAddCommGrp`, `Paper.coveringCoverage`,
and `Paper.freeCondensedFunctor` reports only `propext`, `Classical.choice`,
and `Quot.sound`; their defining data are not hollow. The existing postponed
proof of the reviewed theorem is `Paper.topologicalCriterion`. This review
adds no proof obligations or definitions.

Every hypothesis and conclusion of Theorem 10.14 is present with the same
meaning. The explicit projection equations are the redundant split-kernel
consequence stated on pp. 70–71. No semantic defect was found.

Verdict: locked
