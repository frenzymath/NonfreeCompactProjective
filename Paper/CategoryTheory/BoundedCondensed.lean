import Mathlib.CategoryTheory.Sites.Coverage
import Mathlib.CategoryTheory.Sites.Sheaf
import Paper.SetTheory.StrongLimit
import Paper.Topology.TestSpaceCategory
import Paper.Topology.CoveringFamily
import Paper.Topology.TestSpaceOverlap
import Paper.Topology.CoveringCoverage
import Paper.Topology.GeneratedTopology
import Paper.CategoryTheory.Presheaf
import Paper.CategoryTheory.PresheafMorphism
import Paper.CategoryTheory.SheafEqualizer
import Paper.CategoryTheory.CondensedAbelian
import Paper.CategoryTheory.EmptyCoverZero

universe u

open CategoryTheory

namespace Paper

/--
The fixed-bound category of condensed abelian groups from Definition 10.2.

Source: Definitions 10.1--10.2, pp. 65--66 of
`literature/nonfree_tree_algebra_lecture.pdf`.

For an uncountable strong-limit cardinal `κ`, the paper's bounded test site is
`TestSpaceCategory κ`, with finite jointly-surjective covering families and the
generated Grothendieck topology `generatedTopology κ hκ.1.le`.  The abelian
presheaves are `AbelianPresheaf κ`, and the condensed objects are the full
sheaf subcategory supplied by `CondensedAbelianCategory`.  Thus morphisms are
exactly natural transformations of the underlying presheaves.  The pairwise
overlap construction and `sheafEqualizerCriterion` give the equalizer/gluing
condition for every finite cover, while `sheaf_isZero_of_isEmpty` records the
empty-cover consequence for values on empty test spaces.

The strict cardinal bound applies only to the compact-Hausdorff test spaces.
The coefficient groups may have cardinality at least `κ`; no value-group bound
or regularity assumption is added.  This definition is a specialization at a
single fixed strong-limit bound and is not Mathlib's universe-indexed
`CondensedAb` category.
-/
abbrev CondensedAbelianGroups (κ : Cardinal.{u})
    (hκ : IsUncountableStrongLimit κ) :=
  CondensedAbelianCategory κ hκ.1.le

end Paper
