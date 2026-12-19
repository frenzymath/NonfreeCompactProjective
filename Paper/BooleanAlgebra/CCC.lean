import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Pairwise.Basic

/-!
# The countable chain condition for Boolean algebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.18, p. 9.
The paper's antichains consist of pairwise disjoint positive Boolean elements.
-/

namespace Paper.BooleanAlgebra

/-- A Boolean algebra satisfies the countable chain condition if every set of pairwise disjoint
nonzero elements is countable, including the finite case.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.18, p. 9.
Here `a ≠ ⊥` expresses positivity, and `Disjoint a b` is equivalent to `a ⊓ b = ⊥`.
The condition concerns sets of elements, rather than the indices of a possibly repeated family.
-/
def IsCCC (B : Type*) [BooleanAlgebra B] : Prop :=
  ∀ s : Set B, (∀ a ∈ s, a ≠ ⊥) → s.PairwiseDisjoint id → s.Countable

end Paper.BooleanAlgebra
