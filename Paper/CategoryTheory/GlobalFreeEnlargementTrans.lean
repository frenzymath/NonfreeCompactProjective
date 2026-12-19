import Paper.CategoryTheory.GlobalFreeEnlargementHom
import Paper.CategoryTheory.GlobalFreeRawTrans

/-! # Specified global free enlargements are transitive

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The specified global free enlargements are transitive. Source: §10.5,
p. 73. Proof: apply the localization functor to raw transitivity. -/
theorem globalFreeEnlargeIso_trans {κ μ ν : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (hν : IsUncountableStrongLimit ν) (h : κ < μ) (h' : μ < ν)
    (X : TestSpaceCategory κ) :
    (globalFreeEnlargeIso hκ hμ h X).hom ≫
      (globalFreeEnlargeIso hμ hν h' ((boundedSiteInclusion h.le).obj X)).hom =
        (globalFreeEnlargeIso hκ hν (h.trans h') X).hom := by
  simp only [globalFreeEnlargeIso_hom, ← Functor.map_comp]
  rw [freeRawEnlarge_trans]

end

end Paper
