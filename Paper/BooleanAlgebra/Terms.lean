import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Boolean terms, equations, and signed cells

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.8, pp. 5–6.

The ordered variable slots of a term are indexed by `Fin n`. Terms are finite syntax,
without quotienting by Boolean identities. Their evaluation uses the operations of the
chosen Boolean algebra. An equation holds at a tuple exactly when its two term values agree.

A sign list is a function `Fin n → Bool`, with `true` denoting the paper's sign `1` and
`false` its sign `0`. Signed cells use `Finset.inf`, so only finite meets are required.
The empty cell is the unit, including in a trivial Boolean algebra. Inputs may repeat.
-/

namespace Paper

/-- Finite Boolean expressions in `n` ordered variable slots.

Source: Definition 2.8, p. 5 of `literature/nonfree_tree_algebra_lecture.pdf`.
The constructors are exactly variables, zero, one, meet, join, and complement.
In particular, constant terms exist even when `n = 0`.
-/
inductive BooleanTerm (n : ℕ) : Type
  /-- The variable in the indicated slot. -/
  | var (i : Fin n)
  /-- The constant zero. -/
  | bot
  /-- The constant one. -/
  | top
  /-- The meet of two terms. -/
  | inf (s t : BooleanTerm n)
  /-- The join of two terms. -/
  | sup (s t : BooleanTerm n)
  /-- The complement of a term. -/
  | compl (t : BooleanTerm n)

/-- Evaluate a Boolean term by substituting the given tuple and performing its operations.

Source: Definition 2.8, p. 5 of `literature/nonfree_tree_algebra_lecture.pdf`.
The definition is structural recursion on the finite syntax and applies to every Boolean
algebra; no nontriviality or completeness assumption is imposed.
-/
def BooleanTerm.eval {n : ℕ} {B : Type*} [BooleanAlgebra B] :
    BooleanTerm n → (Fin n → B) → B
  | .var i, b => b i
  | .bot, _ => ⊥
  | .top, _ => ⊤
  | .inf s t, b => s.eval b ⊓ t.eval b
  | .sup s t, b => s.eval b ⊔ t.eval b
  | .compl t, b => (t.eval b)ᶜ

/-- A Boolean equation consists of two terms in the same ordered list of variable slots.

Source: Definition 2.8, p. 5 of `literature/nonfree_tree_algebra_lecture.pdf`.
This is syntax for an equation; whether it holds depends on the input tuple and algebra.
-/
structure BooleanEquation (n : ℕ) where
  /-- The left-hand term. -/
  lhs : BooleanTerm n
  /-- The right-hand term. -/
  rhs : BooleanTerm n

/-- A Boolean equation holds at a tuple when its two evaluations agree.

Source: Definition 2.8, p. 5 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/
def BooleanEquation.Holds {n : ℕ} {B : Type*} [BooleanAlgebra B]
    (e : BooleanEquation n) (b : Fin n → B) : Prop :=
  e.lhs.eval b = e.rhs.eval b

/-- The signed cell of a tuple: meet the input at each `true` sign and its complement
at each `false` sign. The meet of the empty tuple is the unit.

Source: Definition 2.8, p. 6 of `literature/nonfree_tree_algebra_lecture.pdf`.
The meet is indexed by variable slots, so repeated inputs are allowed and retain their
independent signs. Only a finite meet is taken; no complete lattice instance is needed.
-/
def signedCell {n : ℕ} {B : Type*} [BooleanAlgebra B]
    (b : Fin n → B) (ε : Fin n → Bool) : B :=
  Finset.univ.inf fun i ↦ if ε i then b i else (b i)ᶜ

end Paper
