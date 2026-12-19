import Paper.CategoryTheory.FreeEvaluation

/-! # Free identity bracket restricts to the bracket of a map

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Free brackets restrict by precomposition, including over empty spaces.
Source: Definition 10.4, p. 67. Proof: apply the evaluation formula to the
identity morphism of the free sheaf. -/
theorem freeCondensedBracket_restrict {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (X U : TestSpaceCategory κ) (f : U ⟶ X) :
    (freeCondensedAbelian hκ X).obj.map f.op
      (freeCondensedBracket hκ X X (𝟙 X)) = freeCondensedBracket hκ X U f := by
  exact (freeCondensedEvaluation_app hκ X _ (𝟙 _) U f).symm

end

end Paper
