import Paper.CategoryTheory.BoundedLeftKan
import Paper.CategoryTheory.BoundedSiteCocontinuous

/-!
# The unit for extension between bounded sites

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Proposition 10.16,
the paragraph beginning "We show that the unit", printed pp. 72--73.

The canonical map from a smaller-site sheaf to its sheafified left Kan extension,
restricted back to the smaller site, is an isomorphism. The map is the existing
`boundedSiteExtensionUnit`, so the result concerns the construction in the paper.
-/

universe u

open CategoryTheory

namespace Paper

/-- The unit from a smaller-site sheaf to its restricted extension is an isomorphism.

Source: the unit argument in the proof of Proposition 10.16, printed pp. 72--73 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: write `F'` for the left Kan extension of the underlying presheaf of `F`.
For every smaller test space `U`, the pointwise Kan formula has terminal indexing
object `(U, identity)`, since the site inclusion is full and faithful. Consequently
the Kan unit identifies `F(U)` with `F'(U)`, naturally in the smaller test space.

First prove injectivity of the displayed unit on every smaller test space `U`.
If two sections have the same image in the sheafification of `F'`, local equality
for sheafification gives a larger-site cover on which their representatives in
`F'` agree. Covers can be taken finite because finite jointly surjective families
form a basis for the topology. Refine that cover by smaller test spaces using
Lemma 10.15 (`exists_small_cover_refinement`). Naturality of the Kan unit and its
pointwise isomorphisms turn these equalities into equalities of the restrictions
of the original sections of `F`. Separatedness of `F` makes the two sections equal.

For surjectivity, take a section of the sheafification over a smaller `U`. Local
existence for sheafification gives a finite larger-site cover with representatives
in `F'`. Refine by smaller test spaces using Lemma 10.15 and use the pointwise Kan
isomorphisms to regard the restricted representatives as sections of `F`. Their
images agree on every overlap, being restrictions of the given section. Those
overlaps are smaller test spaces, so the injectivity just proved makes the
representatives compatible. The sheaf condition for `F` glues them over `U`.
The image of the glued section is the given section, by separatedness of the
larger-site sheaf on the included smaller cover.

Thus every component of the underlying natural transformation is a bijective
abelian-group homomorphism, hence an isomorphism. Componentwise isomorphisms give
an isomorphism of presheaves, and the full inclusion of sheaves reflects it.
The empty space and empty covering family are included: the sheaf condition
there forces the section group to be trivial, and gluing uses the empty family.
-/
theorem boundedSiteExtensionUnit_isIso
    {κ κ' : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ') (hκκ' : κ < κ')
    (F : CondensedAbelianGroups κ hκ) :
    IsIso (boundedSiteExtensionUnit hκ hκ' hκκ' F) := by
  have : ∀ X : (TestSpaceCategory κ')ᵒᵖ,
      CategoryTheory.Limits.HasLimitsOfShape
        (StructuredArrow X (equivSmallModel (TestSpaceCategory κ')).inverse.op)
        AddCommGrpCat.{u} := fun _ ↦
    CategoryTheory.Limits.hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have : (generatedTopology κ' hκ'.1.le).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  have : (boundedSiteInclusion hκκ'.le).IsCocontinuous
      (generatedTopology κ hκ.1.le) (generatedTopology κ' hκ'.1.le) :=
    boundedSiteInclusion_isCocontinuous hκ hκ' hκκ'
  have : (boundedSiteInclusion hκκ'.le).Full :=
    (boundedSiteInclusionFullyFaithful hκκ'.le).full
  have : (boundedSiteInclusion hκκ'.le).Faithful :=
    (boundedSiteInclusionFullyFaithful hκκ'.le).faithful
  have : IsIso (boundedPresheafExtensionUnit hκκ'.le) := by
    change IsIso ((boundedSiteInclusion hκκ'.le).op.lanUnit)
    infer_instance
  have : IsIso ((boundedPresheafExtensionUnit hκκ'.le).app F.obj) := inferInstance
  have hαi : Presheaf.IsLocallyInjective (generatedTopology κ hκ.1.le)
      ((boundedPresheafExtensionUnit hκκ'.le).app F.obj) := inferInstance
  have hαs : Presheaf.IsLocallySurjective (generatedTopology κ hκ.1.le)
      ((boundedPresheafExtensionUnit hκκ'.le).app F.obj) := inferInstance
  let η := toSheafify (generatedTopology κ' hκ'.1.le)
    ((boundedPresheafExtension hκκ'.le).obj F.obj)
  have hηi : Presheaf.IsLocallyInjective (generatedTopology κ hκ.1.le)
      (Functor.whiskerLeft (boundedSiteInclusion hκκ'.le).op η) :=
    Presheaf.isLocallyInjective_whisker _ (generatedTopology κ' hκ'.1.le) _ η
  have hηs : Presheaf.IsLocallySurjective (generatedTopology κ hκ.1.le)
      (Functor.whiskerLeft (boundedSiteInclusion hκκ'.le).op η) :=
    Presheaf.isLocallySurjective_whisker _ (generatedTopology κ' hκ'.1.le) _ η
  apply (Sheaf.isLocallyBijective_iff_isIso _).mp
  constructor
  · change Presheaf.IsLocallyInjective (generatedTopology κ hκ.1.le)
      ((boundedPresheafExtensionUnit hκκ'.le).app F.obj ≫
        Functor.whiskerLeft (boundedSiteInclusion hκκ'.le).op η)
    exact @Presheaf.isLocallyInjective_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hαi hηi
  · change Presheaf.IsLocallySurjective (generatedTopology κ hκ.1.le)
      ((boundedPresheafExtensionUnit hκκ'.le).app F.obj ≫
        Functor.whiskerLeft (boundedSiteInclusion hκκ'.le).op η)
    exact @Presheaf.isLocallySurjective_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hαs hηs

end Paper
