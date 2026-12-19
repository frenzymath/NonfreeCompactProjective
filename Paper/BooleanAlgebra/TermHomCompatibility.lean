import Paper.BooleanAlgebra.TermSyntax
import Mathlib.Order.Hom.BoundedLattice

/-!
# Boolean homomorphisms commute with finite-term evaluation

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the substitution argument after
Definition 2.15, p. 8.

The finite Boolean syntax and its evaluation are imported from
`Paper.BooleanAlgebra.TermSyntax`. Mathlib's `BoundedLatticeHom` is the Boolean
homomorphism used here: it preserves bottom, top, meet and join by its fields, and
preserves complement in a Boolean algebra by `map_compl'`.
-/

universe u v w

namespace Paper

/-- A Boolean homomorphism commutes with evaluation of every finite Boolean term.

Source: the concrete presentation construction following Definition 2.15, p. 8 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: induct on the finite term. For a symbol, both sides are `f (d s)`. For the
bottom and top terms, use the bottom and top preservation fields of `f`. For an
infimum or supremum, apply the induction hypotheses and the corresponding meet or
join preservation field. For a complement, apply the induction hypothesis and
`map_compl'`, which supplies complement preservation for a bounded lattice
homomorphism between Boolean algebras. This covers every finite term, without any
finiteness or nontriviality assumption on the symbol or Boolean-algebra types.
-/
theorem BooleanTerm.eval_hom {S : Type u} {D : Type v} {E : Type w}
    [BooleanAlgebra D] [BooleanAlgebra E] (f : BoundedLatticeHom D E)
    (d : S → D) (t : BooleanTerm S) :
    f (t.eval d) = t.eval (fun s ↦ f (d s)) := by
  induction t <;> simp_all [BooleanTerm.eval, map_compl']

end Paper
