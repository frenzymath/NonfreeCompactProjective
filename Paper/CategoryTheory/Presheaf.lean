import Mathlib.Algebra.Category.Grp.Basic
import Paper.Topology.TestSpaceCategory

/-!
# Abelian presheaves on the bounded test site

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.2, p. 66.

The paper's abelian-group-valued presheaves are the functors from the opposite of
the bounded compact-Hausdorff test-space category to `AddCommGrpCat`.  The
opposite category records contravariance: a morphism `f : V ⟶ U` in the test
site is sent by a presheaf to a homomorphism from the value on `U` to the value
on `V`.  The functor identity and composition laws are precisely the identity
and restriction laws in the paper.  Values are arbitrary bundled abelian
groups; no cardinality condition is imposed on them.
-/

universe u

open CategoryTheory

namespace Paper

/-- An abelian-group-valued presheaf on the bounded test site `Cκ`.

Source: Definition 10.2, first paragraph, p. 66 of
`literature/nonfree_tree_algebra_lecture.pdf`.

This is the specialization of Mathlib's presheaf type `Cᵒᵖ ⥤ A` to
`C = TestSpaceCategory κ` and `A = AddCommGrpCat`.  Thus for a test-space
morphism `f : V ⟶ U`, the component `M.map f.op` is the restriction
homomorphism `M(U) → M(V)`; `map_id` and `map_comp` give the two functoriality
laws stated in the source.  In particular, the value on the empty test space
is an arbitrary abelian group at this presheaf stage, before any sheaf
condition is imposed, and the value groups are not required to be smaller than
`κ`.
-/
abbrev AbelianPresheaf (κ : Cardinal.{u}) :=
  (TestSpaceCategory κ)ᵒᵖ ⥤ AddCommGrpCat.{u}

end Paper
