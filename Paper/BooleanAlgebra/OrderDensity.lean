import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Order density in a Boolean algebra

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Definition 8.1,
p. 58 of `literature/nonfree_tree_algebra_lecture.pdf`.

The paper's zero is the bottom element `⊥`. A subset is order dense when every strictly
positive element bounds a strictly positive member of the subset.
-/

namespace Paper

/-- Order density of a subset of a Boolean algebra, as in Definition 8.1, p. 58 of
`literature/nonfree_tree_algebra_lecture.pdf`: every positive `x` has a positive member
of `K` below it. No nontriviality assumption on the Boolean algebra is needed. -/
def IsOrderDense {B : Type*} [BooleanAlgebra B] (K : Set B) : Prop :=
  ∀ x : B, ⊥ < x → ∃ b ∈ K, ⊥ < b ∧ b ≤ x

end Paper
