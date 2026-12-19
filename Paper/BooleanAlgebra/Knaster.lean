import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Pairwise

/-!
# The Knaster property for Boolean algebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 6.14, §6.4, p. 41.
Compatibility means that the meet is nonzero. Subfamilies are selected by indices, so the
elements of the original family need not be distinct.
-/

universe u

namespace Paper

/-- A Boolean algebra is Knaster if every uncountable indexed family of nonzero elements
has an uncountable set of indices on which the elements have pairwise nonzero meet.
This is Definition 6.14, §6.4, p. 41 of `literature/nonfree_tree_algebra_lecture.pdf`.

There is no injectivity hypothesis on `b`: repeated elements are allowed, and `Set.Pairwise`
compares distinct indices. Nontriviality is not required; the one-element algebra satisfies
the condition vacuously because it has no nonzero elements.

Index types are taken in the universe of `B`. This does not restrict the mathematical
property: an uncountable family in any universe has a subfamily indexed by the first
uncountable ordinal, whose index type can be lifted to this universe. A compatible
uncountable subfamily of that restriction is one of the original family as well. -/
def IsKnaster (B : Type u) [BooleanAlgebra B] : Prop :=
  ∀ (ι : Type u), ¬ Countable ι → ∀ b : ι → B, (∀ i, b i ≠ ⊥) →
    ∃ s : Set ι, ¬ s.Countable ∧ s.Pairwise (fun i j ↦ b i ⊓ b j ≠ ⊥)

end Paper
