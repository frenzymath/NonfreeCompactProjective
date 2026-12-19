import Paper.CategoryTheory.GlobalFreeRawHom
import Paper.CategoryTheory.FreeBracketRestriction

/-! # Raw free enlargement preserves every bracket

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Raw enlargement sends every smaller bracket to the same larger bracket.
Source: Definition 10.4 and Proposition 10.16, pp. 67 and 73. Proof: the
evaluation-inverse formula sends a bracket to restriction of its specified
identity value. Naturality of the restriction identification moves that
restriction outside, and its inverse cancels its hom. -/
theorem freeRawEnlarge_bracket {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (h : κ < μ) (X U : TestSpaceCategory κ) (f : U ⟶ X) :
    (freeRawEnlarge hκ hμ h X).hom.app (op U)
      (freeCondensedBracket hκ X U f) =
        freeCondensedBracket hμ ((boundedSiteInclusion h.le).obj X)
          ((boundedSiteInclusion h.le).obj U) ((boundedSiteInclusion h.le).map f) := by
  rw [freeRawEnlarge_hom]
  change ((globalBoundedRestrictionIso hκ hμ h).hom.app _).app (op U)
    (((freeCondensedHomEquiv hκ X _).symm _).hom.app (op U)
      (freeCondensedBracket hκ X U f)) = _
  rw [freeCondensedHomEquiv_symm_app]
  let B := freeCondensedAbelian hμ ((boundedSiteInclusion h.le).obj X)
  let r := globalBoundedRestrictionIso hκ hμ h
  let m := ((r.inv.app B).app (op X))
    (freeCondensedBracket hμ _ _ (𝟙 _))
  have hn := ConcreteCategory.congr_hom ((r.hom.app B).naturality f.op) m
  change ((r.hom.app B).app (op U))
      (((globalBoundedRestriction hκ hμ h).obj B).obj.map f.op m) =
    B.obj.map ((boundedSiteInclusion h.le).map f).op
      (((r.hom.app B).app (op X)) m) at hn
  refine hn.trans ?_
  dsimp only [m]
  rw [show ((r.hom.app B).app (op X))
    (((r.inv.app B).app (op X)) (freeCondensedBracket hμ _ _ (𝟙 _))) =
      freeCondensedBracket hμ _ _ (𝟙 _) from
        Iso.inv_hom_id_apply ((r.app B).app (op X)) _]
  exact freeCondensedBracket_restrict hμ _ _ _

end

end Paper
