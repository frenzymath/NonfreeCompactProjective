import Paper.CategoryTheory.GlobalFreeData
import Paper.CategoryTheory.GlobalFreeRawData

/-! # Global free enlargement is the localization of raw enlargement

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Localization takes raw free enlargement to the specified enlargement
isomorphism. Source: Proposition 10.16 and §10.5, p. 73. Proof: expand the
two composites and use functoriality of localization. -/
theorem globalFreeEnlargeIso_hom {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (h : κ < μ) (X : TestSpaceCategory κ) :
    (globalFreeEnlargeIso hκ hμ h X).hom =
      (MorphismProperty.Q globalCondensedTransitions).map (freeRawEnlarge hκ hμ h X) := by
  exact ((MorphismProperty.Q globalCondensedTransitions).map_comp _ _).symm

end

end Paper
