import Paper.BooleanAlgebra.Hom
import Paper.BooleanAlgebra.OrderDensity

/-!
# Dense Boolean subalgebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 3.28, page 21.

A Boolean subalgebra is dense when every strictly positive element of the ambient
algebra bounds a strictly positive element of the subalgebra. This is the specialization
of `Paper.IsOrderDense` to a Boolean subalgebra's carrier, so we reuse that predicate.
The witness may equal the element it approximates. No nontriviality or completeness
assumption is part of this definition.
-/

namespace Paper

/-- A dense subalgebra in the sense of Definition 3.28, page 21 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Explicitly, for every `c : C` with `⊥ < c`, there is `a ∈ A` with `⊥ < a` and `a ≤ c`.
The Boolean operations on `A` are inherited from `C` through `BooleanSubalgebra`.
This abbreviation uses the same order-density predicate as Definition 8.1.
-/
abbrev IsDenseSubalgebra {C : Type*} [BooleanAlgebra C] (A : BooleanSubalgebra C) : Prop :=
  IsOrderDense (A : Set C)

end Paper
