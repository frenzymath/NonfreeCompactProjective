import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Paper.BooleanAlgebra.Presentation

/-!
# Boolean terms in finitely many ordered slots and their signed cells

Source: Definition 2.8, pp. 5–6 of `literature/nonfree_tree_algebra_lecture.pdf`.

The finite-slot syntax is the existing arbitrary-symbol syntax specialized to `Fin n`.
Thus finite-slot terms and presentation terms share the same constructors and evaluation.
In particular, a variable in slot `i` is `BooleanTerm.symbol i`. No semantic quotient is
taken. Equations use the existing `BooleanEquation.Satisfies` evaluation predicate.
The signed cell uses a finite meet, with the empty meet equal to the unit.
-/

namespace Paper

/-- Boolean terms in `n` ordered slots, using the symbol syntax of Definition 2.15.

Source: Definition 2.8, p. 5 of `literature/nonfree_tree_algebra_lecture.pdf`.
Specializing the symbol type to `Fin n` gives exactly the variables, constants zero and
one, meet, join, and complement of that definition. Evaluation is `BooleanTerm.eval`.
Constant terms exist even when `n = 0`.
-/
abbrev FiniteBooleanTerm (n : ℕ) : Type := BooleanTerm (Fin n)

/-- Boolean equations in `n` ordered slots, with satisfaction given by equality of
the two term evaluations through `BooleanEquation.Satisfies`.

Source: Definition 2.8, p. 5 of `literature/nonfree_tree_algebra_lecture.pdf`.
This reuses the equation syntax of Definition 2.15 with symbol type `Fin n`.
-/
abbrev FiniteBooleanEquation (n : ℕ) : Type := BooleanEquation (Fin n)

/-- The meet of the factors selected by the signs of a finite input tuple.

Source: Definition 2.8, p. 6 of `literature/nonfree_tree_algebra_lecture.pdf`.
At a true sign choose the input; at a false sign choose its complement. The empty
tuple has cell top. Repeated inputs, zero cells, and trivial Boolean algebras are allowed.
-/
def finiteSignedCell {n : ℕ} {B : Type*} [BooleanAlgebra B]
    (b : Fin n → B) (ε : Fin n → Bool) : B :=
  Finset.univ.inf fun i ↦ if ε i then b i else (b i)ᶜ

end Paper
