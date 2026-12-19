import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.BooleanSubalgebra

/-!
# Boolean retractions

This module formalizes the retraction part of Definition 8.1 in
`literature/nonfree_tree_algebra_lecture.pdf`, p. 58.
-/

namespace Paper

/-- A Boolean homomorphism onto a Boolean subalgebra is a retraction when it fixes every element
of that subalgebra (Definition 8.1, `literature/nonfree_tree_algebra_lecture.pdf`, p. 58).

`BoundedLatticeHom` preserves the finite Boolean operations, including complement by
`map_compl'`. The retraction condition is the pointwise equation `p (D.subtype d) = d`.
No preservation of arbitrary joins is required.
-/
def IsBooleanRetraction {B : Type*} [BooleanAlgebra B] (D : BooleanSubalgebra B)
    (p : BoundedLatticeHom B D) : Prop :=
  Function.LeftInverse p D.subtype

end Paper
