import Paper.BooleanAlgebra.Presentation

/-!
# Boolean terms and satisfaction of relations

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.15 and the concrete
construction immediately following it, p. 8.

The imported `Paper.BooleanTerm S` is finite syntax in an arbitrary symbol type `S`, with
constructors `symbol`, `bot`, `top`, `compl`, `inf`, and `sup`. Its structurally recursive
`eval` substitutes an assignment into any Boolean algebra. `Paper.BooleanEquation S` records
two terms, and `Paper.BooleanEquation.Satisfies` asserts equality of their evaluations.
This module adds satisfaction of an arbitrary set of those equations, using the existing
syntax and evaluation without imposing finiteness on the symbols or relations.
-/

universe u v

namespace Paper

/-- An assignment satisfies a set of Boolean relations when it satisfies every equation
in that set.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.15, p. 8.
The symbol type and relation set may be empty or infinite, and the receiving Boolean
algebra may be trivial. Each individual term is finite by its inductive construction.
-/
def SatisfiesBooleanRelations {S : Type u} {D : Type v} [BooleanAlgebra D]
    (R : Set (BooleanEquation S)) (d : S → D) : Prop :=
  ∀ e ∈ R, e.Satisfies d

end Paper
