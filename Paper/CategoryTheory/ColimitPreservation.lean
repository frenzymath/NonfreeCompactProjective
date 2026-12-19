import Mathlib.CategoryTheory.Adjunction.Limits
import Paper.CategoryTheory.SitePair

/-!
# Colimits and the bounded-site extension

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.16,
printed p. 73, sentence “The left adjoint preserves colimits”.

The extension functor `L` between the two bounded sheaf categories is left
adjoint to restriction.  The paper's colimit assertion is therefore the
standard left-adjoint colimit theorem, stated here with the concrete bounded
site categories and restriction functor supplied by `SitePair`.
-/

universe u

open CategoryTheory Limits

namespace Paper

/-- The bounded-site extension preserves all colimits once its adjunction with
restriction is supplied.

Source: Proposition 10.16, p. 73.  The preceding adjunction identifies `L` as
a left adjoint to `boundedSiteRestriction`; applying
`CategoryTheory.Adjunction.leftAdjoint_preservesColimits` gives preservation of
all colimits of the size allowed by the source and target categories.  No
extra completeness or exactness hypothesis is required.
-/
theorem extension_preserves_colimits
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ')
    (L : CondensedAbelianGroups κ hκ ⥤ CondensedAbelianGroups κ' hκ')
    (adj : L ⊣ boundedSiteRestriction hκ hκ' hκκ') :
    PreservesColimits L := by
  exact adj.leftAdjoint_preservesColimits

end Paper
