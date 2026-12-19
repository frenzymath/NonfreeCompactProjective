import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Paper.BooleanAlgebra.OrderDensity

/-!
# Boolean completion data

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Definition 6.1, p. 35,
with density as in Definition 3.28, p. 21, and Definition 8.1, p. 58 of
`literature/nonfree_tree_algebra_lecture.pdf`.

A completion retains its complete Boolean algebra and the specified dense embedding of the
original algebra. The carrier universe is independent of the universe of the original algebra.
-/

universe u v

namespace Paper

/-- A completion of a Boolean algebra `A` (Definition 6.1, p. 35 of
`literature/nonfree_tree_algebra_lecture.pdf`), including the specified embedding.

The range of an injective Boolean homomorphism is the copy of `A` contained in the completion.
Density means that every positive element of the completion bounds a positive element of that
range, exactly as in Definitions 3.28 and 8.1. -/
structure BooleanCompletionData (A : Type u) [BooleanAlgebra A] where
  /-- The underlying type of the complete algebra in Definition 6.1. -/
  Carrier : Type v
  /-- All subsets of the completion have joins, as required in Definition 6.1. -/
  [completeBooleanAlgebra : CompleteBooleanAlgebra Carrier]
  /-- The specified Boolean homomorphism identifying `A` with a subalgebra (Definition 6.1). -/
  embedding : BoundedLatticeHom A Carrier
  /-- The specified homomorphism is an embedding (Definition 6.1). -/
  embedding_injective : Function.Injective embedding
  /-- The copy of `A` is order dense in the complete algebra (Definitions 6.1 and 3.28). -/
  orderDense : IsOrderDense (Set.range embedding)

attribute [instance] BooleanCompletionData.completeBooleanAlgebra

end Paper
