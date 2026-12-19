import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Colimits
import Paper.CategoryTheory.BoundedCondensed

universe u

namespace Paper

open CategoryTheory
open CategoryTheory.Limits

/--
The bounded test site admits additive-group-valued sheafification after the
standard auxiliary coefficient-universe lift.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definitions 10.2--10.4,
combined with Mathlib's `CategoryTheory.Sites.LeftExact` and the additive-group
limit and colimit constructions.  Covers of a Grothendieck topology form a
small preorder with a top and binary intersections; their opposites are
filtered.  `Mathlib.Algebra.Category.Grp.Colimits` supplies the needed colimits
in `AddCommGrpCat`, while `Mathlib.Algebra.Category.Grp.Limits` supplies finite
limits and preservation by the forgetful functor.  The generic plus-plus
adjunction therefore gives `HasSheafify`; the universe is raised to `u+1` only
to satisfy the size relation between the bounded site and the coefficient
category.  No change is made to the fixed cardinal bound or to the test spaces.
-/
theorem hasSheafifyAddCommGrp
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) :
    HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} := by
  infer_instance

end Paper
