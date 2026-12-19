import Mathlib.Order.Hom.BoundedLattice

/-!
# Kernels of Boolean homomorphisms

This module formalizes the kernel in Definition 8.1 of
`literature/nonfree_tree_algebra_lecture.pdf`, page 58.
Boolean homomorphisms are represented by `BoundedLatticeHom`; between Boolean algebras these
automatically preserve complements by `map_compl'`.
-/

namespace Paper

/-- The kernel of a Boolean homomorphism is its fiber over zero, represented by `⊥`.

Source: Definition 8.1 (Kernel), `literature/nonfree_tree_algebra_lecture.pdf`, page 58.
-/
def booleanKernel {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
    (f : BoundedLatticeHom B C) : Set B :=
  {b | f b = ⊥}

end Paper
