import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Direct products of Boolean algebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.6, Section 2.1,
page 5.

The direct product of Boolean algebras `B` and `C` is Mathlib's ordinary product
type `B × C`, equipped with `Prod.instBooleanAlgebra`. Its bottom and top are
`(⊥, ⊥)` and `(⊤, ⊤)`, and its meet, join, and complement are computed in each
coordinate. In particular, `(b, c) ⊓ (b', c') = (b ⊓ b', c ⊓ c')`, and similarly
for join and complement. All five operation descriptions hold definitionally.

For a family `B : ι → Type*` of Boolean algebras, the product is the dependent
function type `∀ i, B i` with Mathlib's `Pi.instBooleanAlgebra`. Its five Boolean
operations are evaluated at each coordinate. When `ι` is finite this gives the
finite direct product of Definition 2.6; its input algebras are the factors.
For example, `∀ i : Fin n, B i` represents a product of `n` factors. The existing
instance also permits arbitrary index types without changing this construction.

No nontriviality assumption is imposed on the factors. The product over an empty
index type has one element and is the trivial Boolean algebra. A trivial factor
in a binary product is allowed as well. This module reuses the two Mathlib
instances without introducing another product type or Boolean algebra instance.
-/
