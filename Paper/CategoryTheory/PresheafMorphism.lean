import Mathlib.CategoryTheory.NatTrans
import Paper.CategoryTheory.Presheaf

/-!
# Morphisms of abelian presheaves

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.2,
morphism paragraph, p. 66.

The maps between abelian-group-valued presheaves in the paper are precisely
natural transformations between the corresponding functors.  Their components
are homomorphisms of the value groups, and naturality is the assertion that
each component commutes with restriction along every map in the test site.
-/

universe u

open CategoryTheory

namespace Paper

/-- A morphism of abelian presheaves on the bounded test site.

Source: Definition 10.2, morphisms paragraph, p. 66 of
`literature/nonfree_tree_algebra_lecture.pdf`.

This is Mathlib's `NatTrans` specialized to
`Paper.AbelianPresheaf κ`.  Thus a component at `op U` is a homomorphism
`M.obj (op U) ⟶ N.obj (op U)`, and the naturality field says that its square
with `M.map f.op` and `N.map f.op` commutes for every test-space morphism
`f`.  Identity and composition are the standard natural-transformation
identity and composition; no additional pointwise cardinality condition is
imposed on the components.
-/
abbrev AbelianPresheafMorphism {κ : Cardinal.{u}}
    (M N : AbelianPresheaf κ) := NatTrans M N

end Paper
