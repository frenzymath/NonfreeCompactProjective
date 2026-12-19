import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.Coverage
import Paper.CategoryTheory.Presheaf
import Paper.CategoryTheory.PresheafMorphism
import Paper.CategoryTheory.SheafEqualizer
import Paper.Topology.GeneratedTopology

universe u

open CategoryTheory

namespace Paper

/--
The category of `κ`-condensed abelian groups on the bounded compact-Hausdorff site.

Source: Definition 10.2, final paragraph, p. 66 of
`literature/nonfree_tree_algebra_lecture.pdf`.

For a fixed cardinal `κ` with `ℵ₀ ≤ κ`, this is Mathlib's full subcategory
`Sheaf (generatedTopology κ hκ) AddCommGrpCat` of the abelian presheaf category.
Its objects are exactly the functors
`(TestSpaceCategory κ)ᵒᵖ ⥤ AddCommGrpCat` satisfying the finite-cover equalizer
(or, equivalently, compatible-family gluing) condition recorded in
`sheafEqualizerCriterion`.  Because the construction is a full subcategory,
its morphisms are precisely natural transformations of the underlying abelian
presheaves, with the inherited identity and composition.

The parameter `κ` controls only the test spaces and their generated topology.
The coefficient groups `M(U)` have no cardinality bound and may have cardinality
at least `κ`.  The empty-cover consequence `M(∅) = 0` is a theorem about objects
of this category, rather than an additional field in the definition.  This
specialization deliberately does not identify the category with Mathlib's
universe-indexed `CondensedAb`.
-/
abbrev CondensedAbelianCategory (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :=
  Sheaf (generatedTopology κ hκ) AddCommGrpCat.{u}

end Paper
