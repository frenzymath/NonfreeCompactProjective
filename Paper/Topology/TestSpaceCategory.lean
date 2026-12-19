import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.ContinuousMap.Defs
import Paper.SetTheory.StrongLimit

/-!
# Bounded compact-Hausdorff test spaces

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.1, p. 65.

For a fixed cardinal bound `κ`, the paper's test spaces are the compact Hausdorff
spaces whose cardinality is strictly below `κ`.  The category is the full
subcategory of `CompHaus` on this property, so its morphisms remain exactly the
continuous maps between the underlying spaces.  The strong-limit and
uncountability assumptions on `κ` are recorded by `Paper.IsUncountableStrongLimit`;
the category itself is parameterized by the same explicit `κ` and does not impose
any condition on values of later presheaves or sheaves.
-/

universe u

open CategoryTheory

namespace Paper

/-- The strict cardinality predicate for compact Hausdorff test spaces at `κ`.

Source: Definition 10.1, p. 65.  This predicate is imposed on the underlying
space only; it does not mention any coefficient group or presheaf value.
-/
def BoundedTestSpace (κ : Cardinal.{u}) : ObjectProperty (CompHaus.{u}) :=
  fun U => Cardinal.mk U < κ

/-- The bounded test-space category `Cκ` of Definition 10.1.

It is Mathlib's full subcategory on `BoundedTestSpace κ`, hence identities,
composition, and homs are inherited from `CompHaus`; in particular a hom is
exactly a continuous map between the underlying compact Hausdorff spaces.
The intended uses pass a cardinal `κ` satisfying
`IsUncountableStrongLimit κ`.  No cardinal bound is imposed on later value
groups, and no extremal-disconnectedness condition is included here.
-/
abbrev TestSpaceCategory (κ : Cardinal.{u}) :=
  (BoundedTestSpace κ).FullSubcategory

end Paper
