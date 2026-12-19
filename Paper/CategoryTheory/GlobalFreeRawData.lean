import Paper.CategoryTheory.FreeBoundedRepresentative

/-! # Raw free enlargement before localization

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The raw free enlargement, before localization; Proposition 10.16, p. 73. -/
def freeRawEnlarge {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (h : κ < μ) (X : TestSpaceCategory κ) :
    freeBoundedRepresentative hκ X ⟶
      freeBoundedRepresentative hμ ((boundedSiteInclusion h.le).obj X) :=
  (freeBoundedRepresentative hκ X).transition hμ h ≫
    (BoundedCondensedRepresentative.inclusion μ hμ).map
      (freeCondensedExtensionComparison hκ hμ h
        (globalBoundedExtension hκ hμ h) (globalBoundedRestriction hκ hμ h)
        (globalBoundedExtensionAdjunction hκ hμ h)
        (globalBoundedRestrictionIso hκ hμ h) X)

end

end Paper
