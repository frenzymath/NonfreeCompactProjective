import Paper.CategoryTheory.GlobalFreeRawData

/-! # Adjunction formula for raw free enlargement

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The raw enlargement is the free evaluation inverse transported to actual
restriction. Source: Proposition 10.16, p. 73. Proof: naturality of the
restriction identification and the adjunction unit formula cancel the two
adjunction equivalences in the definition of the comparison. -/
theorem freeRawEnlarge_hom {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (h : κ < μ) (X : TestSpaceCategory κ) :
    (freeRawEnlarge hκ hμ h X).hom =
      ((freeCondensedHomEquiv hκ X ((globalBoundedRestriction hκ hμ h).obj
        (freeCondensedAbelian hμ ((boundedSiteInclusion h.le).obj X)))).symm
        (((globalBoundedRestrictionIso hκ hμ h).inv.app _).app (op X)
          (freeCondensedBracket hμ ((boundedSiteInclusion h.le).obj X)
            ((boundedSiteInclusion h.le).obj X) (𝟙 _)))).hom ≫
        (globalBoundedRestrictionIso hκ hμ h).hom.app _ := by
  let c := freeCondensedExtensionComparison hκ hμ h
    (globalBoundedExtension hκ hμ h) (globalBoundedRestriction hκ hμ h)
    (globalBoundedExtensionAdjunction hκ hμ h)
    (globalBoundedRestrictionIso hκ hμ h) X
  have hn := (globalBoundedRestrictionIso hκ hμ h).hom.naturality c
  change ((globalBoundedRestriction hκ hμ h).map c).hom ≫
    (globalBoundedRestrictionIso hκ hμ h).hom.app _ =
      (globalBoundedRestrictionIso hκ hμ h).hom.app _ ≫
        Functor.whiskerLeft (boundedSiteInclusion h.le).op c.hom at hn
  change (globalBoundedExtensionUnit hκ hμ h).app _ ≫
    Functor.whiskerLeft (boundedSiteInclusion h.le).op c.hom = _
  dsimp only [globalBoundedExtensionUnit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [Category.assoc, ← hn, ← Category.assoc]
  change ((globalBoundedExtensionAdjunction hκ hμ h).unit.app _ ≫
    (globalBoundedRestriction hκ hμ h).map c).hom ≫ _ = _
  have eh := ((globalBoundedExtensionAdjunction hκ hμ h).homEquiv_unit (f := c)).symm
  have ec := (globalBoundedExtensionAdjunction hκ hμ h).homEquiv _ _ |>.apply_symm_apply
    ((freeCondensedHomEquiv hκ X _).symm
      (((globalBoundedRestrictionIso hκ hμ h).inv.app _).app (op X)
        (freeCondensedBracket hμ ((boundedSiteInclusion h.le).obj X)
          ((boundedSiteInclusion h.le).obj X) (𝟙 _))))
  exact congrArg (fun t => t.hom ≫ (globalBoundedRestrictionIso hκ hμ h).hom.app _)
    (eh.trans ec)

end

end Paper
