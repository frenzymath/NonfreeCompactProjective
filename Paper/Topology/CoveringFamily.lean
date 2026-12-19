import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.ContinuousMap.Defs
import Paper.Topology.TestSpaceCategory

universe u v

open CategoryTheory

namespace Paper

/--
A finite family of morphisms in the bounded compact-Hausdorff test-space category
is a covering family when the underlying continuous maps are jointly surjective.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.1,
p. 65.  The finite index type `J` may be empty, and each source object may
vary with its index.  The displayed existential condition says directly that
every point of the target is in the range of one of the family maps; it is the
pointwise form of the paper's union-of-ranges condition.  In particular, the
empty family can cover only the empty target, while the singleton identity
family covers every target, including the empty one.
-/
def IsCoveringFamily {κ : Cardinal.{u}} (U : TestSpaceCategory κ)
    {J : Type v} [Fintype J]
    (Uj : J → TestSpaceCategory κ)
    (q : ∀ j, Uj j ⟶ U) : Prop :=
  ∀ u : U.obj, ∃ j : J, ∃ x : (Uj j).obj,
    (ConcreteCategory.hom (C := CompHaus) (q j).hom) x = u

end Paper
