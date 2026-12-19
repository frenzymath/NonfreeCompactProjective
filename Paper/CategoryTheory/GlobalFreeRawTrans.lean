import Paper.CategoryTheory.GlobalFreeRawBracket
import Paper.CategoryTheory.GlobalFreeRawExt

/-! # Raw free enlargements are transitive

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Raw enlargements compose transitively. Source: Proposition 10.16 and
§10.5, p. 73. Proof: free evaluation reduces equality to the identity
bracket, and each of the two enlargement maps preserves that bracket. -/
theorem freeRawEnlarge_trans {κ μ ν : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (hν : IsUncountableStrongLimit ν) (h : κ < μ) (h' : μ < ν)
    (X : TestSpaceCategory κ) :
    freeRawEnlarge hκ hμ h X ≫
      freeRawEnlarge hμ hν h' ((boundedSiteInclusion h.le).obj X) =
        freeRawEnlarge hκ hν (h.trans h') X := by
  apply freeRawHom_ext hκ hν (h.trans h') X
  change (freeRawEnlarge hμ hν h' _).hom.app _
    ((freeRawEnlarge hκ hμ h X).hom.app _
      (freeCondensedBracket hκ X X (𝟙 X))) = _
  rw [freeRawEnlarge_bracket]
  change (freeRawEnlarge hμ hν h' ((boundedSiteInclusion h.le).obj X)).hom.app
    (op ((boundedSiteInclusion h.le).obj X)) _ = _
  rw [freeRawEnlarge_bracket]
  exact (freeRawEnlarge_bracket hκ hν (h.trans h') X X (𝟙 X)).symm

end

end Paper
