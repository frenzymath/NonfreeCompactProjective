import Paper.CategoryTheory.GlobalFreeEnlargementHom
import Paper.CategoryTheory.GlobalFreeRawNaturality

/-! # Specified global free enlargement is natural

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The specified global enlargement is natural in the test space. Source:
Definition 10.4 and §10.5, pp. 67 and 73. Proof: apply localization to
raw naturality. -/
theorem globalFreeEnlargeIso_naturality {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (h : κ < μ) {X Y : TestSpaceCategory κ} (f : X ⟶ Y) :
    (globalFreeAtBound κ hκ).map f ≫ (globalFreeEnlargeIso hκ hμ h Y).hom =
      (globalFreeEnlargeIso hκ hμ h X).hom ≫
        (globalFreeAtBound μ hμ).map ((boundedSiteInclusion h.le).map f) := by
  simp only [globalFreeEnlargeIso_hom]
  change (MorphismProperty.Q globalCondensedTransitions).map _ ≫
    (MorphismProperty.Q globalCondensedTransitions).map _ =
    (MorphismProperty.Q globalCondensedTransitions).map _ ≫
      (MorphismProperty.Q globalCondensedTransitions).map _
  simp only [← Functor.map_comp]
  rw [freeRawEnlarge_naturality]

end

end Paper
