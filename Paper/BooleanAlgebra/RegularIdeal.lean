import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.Ideal
import Mathlib.Order.Concept

/-!
# Ideals fixed by double annihilation

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 6.4 and the completion
model in Proposition 6.5, pp. 36–37.

The annihilator is Mathlib's `upperPolar` for the relation `fun x a ↦ a ⊓ x = ⊥`.
This module defines the carrier and its inclusion order. The complete Boolean algebra
structure is a separate construction.
-/

namespace Paper.BooleanAlgebra

/-- The ideals of a Boolean algebra whose underlying sets equal their double annihilators.

Source: Proposition 6.5, pp. 36–37 of `literature/nonfree_tree_algebra_lecture.pdf`.
`Order.Ideal` expresses the ideals of Definition 6.4: downward closure and nonemptiness
give membership of zero, and directedness gives closure under finite joins. The improper
ideal is allowed, and no nontriviality assumption is imposed.
-/
def RegularIdeal (A : Type*) [BooleanAlgebra A] :=
  {I : Order.Ideal A // (I : Set A) =
    upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
      (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) (I : Set A))}

namespace RegularIdeal

/-- The inclusion order on the fixed ideals, inherited from `Order.Ideal`.

Source: the ordered completion model in Proposition 6.5, p. 36 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/
instance {A : Type*} [BooleanAlgebra A] : PartialOrder (RegularIdeal A) :=
  Subtype.partialOrder _

end RegularIdeal

end Paper.BooleanAlgebra
