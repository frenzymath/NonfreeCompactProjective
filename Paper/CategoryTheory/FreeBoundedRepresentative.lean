import Paper.CategoryTheory.GlobalCondensedPresentation

/-! # Bounded representative of a free sheaf

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The bounded representative of the free sheaf; Definition 10.4, p. 67. -/
def freeBoundedRepresentative {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (X : TestSpaceCategory κ) : BoundedCondensedRepresentative.{u} :=
  ⟨κ, hκ, freeCondensedAbelian hκ X⟩

end

end Paper
