# Semantic review of Proposition 10.16

Task: `review-paper-10.16`, stage 2, group `w010`.
Reviewed target binding: `paper-10.16` →
`Paper.boundedSite_comparison_sameFunctor`, in
`lean/Targets/PassageToLargerSite.lean`.

The current target states Proposition 10.16 faithfully. Its one existential
left adjoint satisfies every preservation clause, and its right adjoint is
identified coherently with restriction on underlying presheaves. All the
categories and free objects in the statement use the same coefficient
universe. No hypothesis or conclusion of the paper is lost or added.

Reviewed target-source SHA-256:
`e25fd91ff88165e4c87c0c40e54464708f32f9bcb82f7e18feeec0b97f74b223`.
The DAG binds the target to the declaration named above. The retained frozen
declaration `Paper.boundedSite_comparison` is a separate declaration.
`lean/Challenge.lean` remains a bootstrap import awaiting the challenge task;
this review covers the task-designated target statement.

## Source and exact statements

Source: `literature/nonfree_tree_algebra_lecture.pdf`, printed p. 72,
Proposition 10.16, with proof on pp. 72–73. The defining conventions are in
Definitions 10.1–10.4, printed pp. 65–67. I read the supplied page-numbered text
and checked the relevant pages by direct `pdftotext -layout` extraction from
the supplied PDF. The following quotations preserve the words; line wrapping
and mathematical typography are normalized.

The ambient hypotheses in §10.5, printed p. 72, are:

> Let κ < κ′ be uncountable strong limit cardinals. Write j for the inclusion of the smaller site into the larger one, where a site here means the category of test spaces with its covering families.

The complete proposition is:

> Proposition 10.16 (Passage to a larger test site). Restriction of abelian sheaves along j has a fully faithful left adjoint L. The functor L preserves colimits, free groups on smaller test spaces, and kernels of split epimorphisms.

On p. 73 the proof specifies the free-object assertion as
`LZ[X] ≅ Z[X]` on the larger site, for every smaller test space `X`.
It identifies preservation of the split kernel using the direct sum
decomposition determined by the section.

The exact current Lean statement, omitting its proof, is:

```lean
theorem boundedSite_comparison_sameFunctor
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ') :
    ∃ (L : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⥤
        Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1})
      (R : Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1} ⥤
        Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
      (_adj : L ⊣ R)
      (_hR : R ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ≅
        sheafToPresheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat ⋙
          (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
            (boundedSiteInclusion hκκ'.le).op),
      L.Full ∧ L.Faithful ∧ PreservesColimits L ∧
        (∀ (X : TestSpaceCategory κ),
          Nonempty (L.obj (freeCondensedAbelian hκ X) ≅
            freeCondensedAbelian hκ' ((boundedSiteInclusion hκκ'.le).obj X))) ∧
        (∀ {M N : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}}
          (f : M ⟶ N) (_e : SplitEpi f),
          PreservesLimit (parallelPair f 0) L)
```

## Hypothesis and conclusion correspondence

| Paper component | Lean counterpart | Assessment |
| --- | --- | --- |
| Arbitrary bounds κ, κ′ | `{κ κ' : Cardinal.{u}}` | The universe records an ambient universe of sets. Both bounds are arbitrary within it. |
| Both bounds uncountable and strong limit | `hκ`, `hκ' : IsUncountableStrongLimit ...` | Exactly `ℵ₀ < κ` and power-set closure below κ, and likewise for κ′. There is no regularity or inaccessibility assumption. |
| κ < κ′ | `hκκ' : κ < κ'` | Exact strict inequality. The `.le` passed to the inclusion retains this theorem's strict premise. |
| Sites of smaller and larger test spaces | `TestSpaceCategory κ`, `TestSpaceCategory κ'`, used by `generatedTopology` | All compact Hausdorff spaces of size strictly below the respective bound, with all continuous maps and finite jointly surjective covers. |
| Abelian sheaves on the two sites | `Sheaf (generatedTopology ...) AddCommGrpCat.{u+1}` | Exactly the finite-cover sheaf categories, with natural-transformation morphisms. Section groups have no cardinal bound relative to κ or κ′. |
| Restriction along j | The existential `R` and the full natural isomorphism `_hR` | `_hR` identifies the entire underlying functor with precomposition by `j.op`, on sheaves, sections, restriction maps and morphisms. This is restriction up to natural isomorphism. |
| Restriction has a left adjoint L | `∃ L R (_adj : L ⊣ R) (_hR : ...), ...` | The adjunction and restriction identification are conclusions, not extra assumptions. The direction is from smaller sheaves to larger sheaves for `L`. |
| That L is fully faithful | `L.Full ∧ L.Faithful` | Surjectivity and injectivity of its map on every hom set. |
| That L preserves colimits | `PreservesColimits L` | Preservation of all small colimit cocones, with the ordinary ambient universe convention. No finite or filtered restriction is imposed. |
| That L preserves free groups on every smaller test space X | `∀ X, Nonempty (L.obj (freeCondensedAbelian hκ X) ≅ freeCondensedAbelian hκ' (j.obj X))` | Exactly the objectwise isomorphism stated and proved in the paper, for the same `L` and the same underlying space `X`. |
| That L preserves kernels of split epimorphisms | `∀ {M N} f (_e : SplitEpi f), PreservesLimit (parallelPair f 0) L` | Preservation of the actual kernel diagram and its limiting cone, including the kernel inclusion. A splitting already implies epimorphism. |

There are no further hypotheses. Every appearance of `L` in the conjunction
refers to the first existential witness. In particular, the free-object
conclusion is unconditional for that witness and every smaller `X`.

The natural isomorphism in `_hR` is an adequate specification of restriction.
The inclusion `sheafToPresheaf` is fully faithful, so a natural isomorphism
between the underlying presheaf functors lifts to a natural isomorphism of
sheaf-valued functors. Transfer of an adjunction along that isomorphism gives
an adjunction to literal restriction. Conversely, literal restriction supplies
such an isomorphism. Thus this formulation has precisely the paper's meaning.

The free-object assertion needs no additional naturality hypothesis. The
paper's proposition asserts preservation of each free object. Moreover, the
given adjunction, coherent restriction identification and free evaluation
universal property determine a canonical comparison, naturally in `X`:
`Hom(LZ[X], G) ≃ (RG)(X) ≃ G(jX) ≃ Hom(Z[jX], G)`.
Yoneda produces the free-object isomorphism. These equivalences are natural
both in `G` and in `X`; consequently the objectwise wording loses none of the
functorial free-object content used by the paper. The actual helper
`freeCondensedExtensionComparison` also constructs this comparison explicitly
as the adjoint transpose of the transported identity generator.

## Definition audit down to Mathlib

The following expands all mathematical definitions that determine the target's
meaning. Ordinary logical connectives, `Exists`, `Nonempty`, cardinal order,
functors and natural transformations retain their standard meanings.

1. **Cardinal hypotheses.** `Paper.IsUncountableStrongLimit`, in
   `Paper/SetTheory/StrongLimit.lean`, is
   `Cardinal.aleph0 < κ ∧ Cardinal.IsStrongLimit κ`.
   Mathlib `SetTheory/Cardinal/Order.lean` defines `IsStrongPrelimit κ` as
   `∀ μ < κ, 2 ^ μ < κ`, and `IsStrongLimit κ` adds `κ ≠ 0`.
   The latter is already implied by uncountability. This is exactly the fixed
   bound of Definition 10.1, with no extra closure condition.

2. **Test spaces.** `Paper.BoundedTestSpace κ U`, in
   `Paper/Topology/TestSpaceCategory.lean`, is `Cardinal.mk U < κ` for
   `U : CompHaus.{u}`. `TestSpaceCategory κ` is the full subcategory on
   that predicate. Mathlib `Topology/Category/CompHaus/Basic.lean` defines
   `CompHaus` as `CompHausLike (fun _ ↦ True)`; `CompHausLike` bundles a
   topological space with compactness and Hausdorffness, and its category
   has continuous maps as morphisms. Mathlib
   `CategoryTheory/ObjectProperty/FullSubcategory.lean` retains all morphisms
   of the ambient category. Thus these are exactly Definition 10.1's spaces
   and maps. Empty spaces and spaces which are not extremally disconnected
   are included.

3. **Finite covers.** `Paper.IsCoveringFamily`, in
   `Paper/Topology/CoveringFamily.lean`, uses a `Fintype` index and the
   pointwise condition `∀ u, ∃ j, ∃ x, q j x = u`. This is exactly joint
   surjectivity in Definition 10.1. The index may be empty. The concrete
   category coercions only expose the underlying continuous functions.
   `Paper.coveringCoverage`, in `Paper/Topology/CoveringCoverage.lean`,
   uses exactly `Presieve.ofArrows Uj q` for such families. Choosing its
   finite indices in `Type` loses no families: each finite family can be
   reindexed by `Fin (Fintype.card J)`, including the empty one.

4. **Generated topology and gluing.** `Paper.generatedTopology`, in
   `Paper/Topology/GeneratedTopology.lean`, applies Mathlib
   `Coverage.toGrothendieck` to this coverage. In
   `CategoryTheory/Sites/Coverage.lean` this is the Grothendieck topology
   generated by the covering presieves. `Paper.testSpaceOverlap`, in
   `Paper/Topology/TestSpaceOverlap.lean`, is the bounded object whose
   underlying space is Mathlib `CompHausLike.pullback f.hom g.hom`:
   the subspace of pairs with equal images. Its projections are the coordinate
   projections. This is exactly the overlap construction on p. 66. The named
   theorem `testSpaceOverlap_properties` supplies only its strict size bound
   and topological properties; it does not supply unknown point or map data.
   The lower bound `ℵ₀ ≤ κ` used here follows from the target's hypotheses.

   Mathlib `Presheaf.IsSheaf`, in `CategoryTheory/Sites/Sheaf.lean`, means
   that every hom-valued type presheaf is a sheaf. The proved
   `Paper.addCommGrpSheaf_iff_forget` identifies this with sheafhood of
   underlying sets for abelian groups, at any coefficient universe.
   `Paper.finiteCoverTypeSheafCriterion` then identifies it with unique gluing
   of compatible sections on precisely the finite families above, with
   compatibility on precisely these overlaps. The group-specialized
   `Paper.sheafEqualizerCriterion` records Definition 10.2's equalizer formula.
   Thus the generated topology adds no sheaf condition and omits none. In
   particular the empty cover forces the section group on the empty space to
   be zero, exactly as on p. 66.

5. **Coefficient groups, presheaves and sheaves.** Mathlib `AddCommGrpCat`,
   in `Algebra/Category/Grp/Basic.lean`, bundles additive commutative groups;
   its morphisms are additive group homomorphisms. A functor
   `(TestSpaceCategory κ)ᵒᵖ ⥤ AddCommGrpCat` is exactly a contravariant
   assignment of groups and restriction homomorphisms satisfying identity
   and composition. Its natural transformations are Definition 10.2's maps
   commuting with restriction. Mathlib `Sheaf J A` is the full subcategory of
   such functors satisfying `Presheaf.IsSheaf J`; `sheafToPresheaf` is its
   full inclusion. No morphisms are removed by imposing sheafhood.

   The displayed target specializes these definitions uniformly at
   `AddCommGrpCat.{u+1}`. The auxiliary universe contains the site data and
   the free objects. The paper explicitly permits a universe containing the
   sites in the construction on p. 72. This convention changes no space
   bound, cover, map, or group operation, and imposes no condition such as
   `|M(U)| < κ`. It is one ambient coefficient universe for both sheaf
   categories and every preservation clause. The lower-coefficient alias
   `Paper.CondensedAbelianGroups` is not used in this target type; no
   identification between different coefficient universes is needed.

6. **Inclusion and restriction.** `Paper.boundedSiteInclusion`, in
   `Paper/CategoryTheory/SitePair.lean`, is Mathlib `ObjectProperty.ιOfLE`
   applied to transitivity of the size inequalities. Its objects have the
   identical underlying compact Hausdorff space and its morphisms are the
   identical continuous maps. It is exactly the paper's `j`.
   Mathlib `Functor.whiskeringLeft`, in `CategoryTheory/Whiskering.lean`,
   evaluated at `j.op`, sends a presheaf `F` to `j.op ⋙ F` and a natural
   transformation to the transformation with the same components at `jU`.
   Therefore the right side of `_hR` is exactly presheaf restriction after
   forgetting sheafhood. The component `_hR.app G` is an isomorphism of
   presheaves, hence is natural in every smaller test-space map; `_hR` itself
   is also natural in every sheaf morphism. It records both required kinds
   of naturality. Existence of `R`, `_adj` and `_hR` is asserted together.

7. **Free objects and sheafification.** In
   `Paper/CategoryTheory/FreeCondensed.lean`, `freePresheafFunctor` is
   Mathlib `uliftYoneda.{u+1}` followed by pointwise `AddCommGrpCat.free`.
   Mathlib `CategoryTheory/Yoneda.lean` defines lifted Yoneda by lifting
   the ordinary representable; its value at `U` is `ULift (U ⟶ X)` and
   restriction is precomposition. `ULift` has its canonical bijection with
   the original hom set, so it adds no generators. Mathlib
   `Algebra/Category/Grp/Adjunctions.lean` defines `AddCommGrpCat.free`
   with value `FreeAbelianGroup` and maps `FreeAbelianGroup.map`. Thus the
   raw presheaf has exactly the formal finite integer combinations of
   continuous maps used to define `F_X` on p. 66, with exactly the stated
   restriction maps.

   `freeCondensedFunctor hκ` composes that presheaf construction with
   `presheafToSheaf`; `freeCondensedAbelian hκ X` is its value at `X`.
   Mathlib `CategoryTheory/Sites/Sheafification.lean` defines
   `presheafToSheaf` as the left adjoint to `sheafToPresheaf`, with its
   adjunction. `Paper.hasSheafifyAddCommGrp` supplies a proved existence
   instance for the actual site and coefficient category. This is precisely
   the sheafification universal property of Definition 10.3 and the
   `Z[X] = F_X^sh` of Definition 10.4. The choice of an adjoint changes
   nothing up to its unique universal-property isomorphism. There is no
   `sorry` supplying object or morphism data.

   `freeCondensedMap` is the induced map of this same functor, so it sends
   the bracket of `f` to that of postcomposition, as in Definition 10.4.
   `Paper.freeCondensedHomEquiv` gives the proved identity-generator
   equivalence `Hom(Z[X], G) ≃ G(X)`, naturally in both variables. The
   free objects at κ and κ′ are instances of this single construction.

8. **Adjunction, full faithfulness and isomorphisms.** Mathlib
   `Adjunction`, in `CategoryTheory/Adjunction/Basic.lean`, consists of
   a natural unit and counit satisfying both triangle laws, equivalently
   the natural hom-set adjunction of the paper's proof. Mathlib
   `Functor.Full` and `Functor.Faithful`, in
   `CategoryTheory/Functor/FullyFaithful.lean`, mean surjectivity and
   injectivity of the hom-set maps. `A ≅ B` means inverse morphisms with
   both inverse identities; `Nonempty (A ≅ B)` asserts their existence.
   For functors, `≅` is a natural isomorphism, so `_hR` contains the
   coherence used above.

9. **Colimit preservation.** Mathlib `PreservesColimits`, in
   `CategoryTheory/Limits/Preserves/Basic.lean`, abbreviates
   `PreservesColimitsOfSize` with both indexing universes set to the target
   category's hom universe, here `u+1`. For every such indexing category
   and diagram, it sends any colimit cocone to a colimit cocone, preserving
   its structure maps and universal property. This is the usual small-colimit
   meaning of the paper, with a universe containing the sites. The assertion
   is not limited by the test-space cardinal bounds and has no extra premise
   requiring a chosen presentation of a colimit. The adjunction also implies
   preservation of any existing colimit for other diagram sizes.

10. **Split epimorphisms and kernels.** Mathlib `SplitEpi f`, in
    `CategoryTheory/EpiMono.lean`, supplies a section `s : N ⟶ M`
    with `s ≫ f = 𝟙 N`. Every split epimorphism is an epimorphism, so
    the absence of a separate `Epi f` premise drops no hypothesis. Universal
    quantification over a specified splitting is equivalent to requiring the
    conclusion whenever a splitting exists; the conclusion does not depend
    on which section is chosen.

    Mathlib `parallelPair f 0`, in
    `CategoryTheory/Limits/Shapes/Equalizers.lean`, is the diagram with
    its two parallel arrows `f` and the zero morphism. Mathlib `kernel f`,
    in `CategoryTheory/Limits/Shapes/Kernels.lean`, is `equalizer f 0`,
    and its inclusion is the equalizer inclusion. `PreservesLimit` means
    that every limit cone on this diagram maps to a limit cone. Since `L`
    is a left adjoint between pointed abelian sheaf categories, it preserves
    the initial/zero object and therefore zero morphisms. Thus the mapped
    diagram is the kernel diagram for `L.map f`, and the target clause
    expresses preservation of the corresponding kernel with its inclusion.
    It does not assert preservation of arbitrary nonsplit kernels.

## Edge cases and verification

- Equal bounds and `κ = ℵ₀` are excluded exactly by the source hypotheses.
  Singular uncountable strong limits remain permitted. No finite closure
  argument adds regularity.
- Empty test spaces, the empty cover and empty overlaps are included.
  The free-object quantifier includes `X = ∅`, whose free sheaf is zero by
  the evaluation universal property and empty-cover condition. Its inclusion
  into the larger site has the same underlying empty space.
- Every smaller compact Hausdorff `X` is included, without a nonemptiness,
  extremal-disconnectedness or stronger cardinal assumption.
- Identity split epimorphisms and their zero kernels are included, as are
  split epimorphisms onto the zero object, whose kernels are their sources.
  The kernel condition concerns the same `L` as the free-object condition
  in all these cases.
- Section groups may have cardinality at least either test-space bound.
  All clauses concern the full sheaf categories in the chosen coefficient
  universe.

Sandbox inspection file:
`lean/.sandbox/w010/review-paper-10.16/ReviewChecks.lean`.
It imports the accepted target, checks its type with universes displayed and
prints axioms for the target, `freeCondensedAbelian`, `generatedTopology`,
`boundedSiteInclusion` and `testSpaceOverlap`. The command was:

```text
tools/lean_file.sh lean/.sandbox/w010/review-paper-10.16/ReviewChecks.lean
```

It passed with exit code 0 in 1.7 seconds through the required global compile
slot. The printed type uses the same `L` and uniformly lifted sheaf categories
throughout. Every printed axiom set was exactly
`[propext, Classical.choice, Quot.sound]`, including that of
`Paper.boundedSite_comparison_sameFunctor`; no `sorryAx` occurred.
This checks the accepted compiled target as well as the source inspection.

This delivery contains only this review report. No shared Lean source or DAG
node is changed, and no theorem or `sorry` is introduced. The report is written
under the assigned sandbox's `files/coord/targets-review/` for publication by
acceptance.

Verdict: locked
