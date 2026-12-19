import Paper.CategoryTheory.GlobalFreeRawBracket
import Paper.CategoryTheory.GlobalFreeRawExt
import Paper.CategoryTheory.FreeMapBracket

/-! # Raw free enlargements commute with bounded free maps

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Raw enlargement commutes with bounded free maps. Source: Definition 10.4
and Proposition 10.16, pp. 67 and 73. Proof: evaluate on the identity
bracket; both sides give the larger bracket of the given continuous map. -/
theorem freeRawEnlarge_naturality {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (h : κ < μ) {X Y : TestSpaceCategory κ} (f : X ⟶ Y) :
    (BoundedCondensedRepresentative.inclusion κ hκ).map (freeCondensedMap hκ f) ≫
      freeRawEnlarge hκ hμ h Y =
        freeRawEnlarge hκ hμ h X ≫
          (BoundedCondensedRepresentative.inclusion μ hμ).map
            (freeCondensedMap hμ ((boundedSiteInclusion h.le).map f)) := by
  apply freeRawHom_ext hκ hμ h X
  change (freeRawEnlarge hκ hμ h Y).hom.app (op X)
    ((freeCondensedMap hκ f).hom.app (op X)
      (freeCondensedBracket hκ X X (𝟙 X))) =
    (freeCondensedMap hμ ((boundedSiteInclusion h.le).map f)).hom.app _
      ((freeRawEnlarge hκ hμ h X).hom.app _
        (freeCondensedBracket hκ X X (𝟙 X)))
  rw [freeCondensedMap_bracket, freeRawEnlarge_bracket, freeRawEnlarge_bracket]
  change _ = (freeCondensedMap hμ ((boundedSiteInclusion h.le).map f)).hom.app
    (op ((boundedSiteInclusion h.le).obj X)) _
  rw [freeCondensedMap_bracket]
  rfl

end

end Paper
