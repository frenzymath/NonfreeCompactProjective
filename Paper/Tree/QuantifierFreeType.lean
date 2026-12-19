import Mathlib.ModelTheory.Complexity
import Paper.Tree.Language

/-!
# Quantifier-free types of tree tuples

This module formalizes Definition 3.6 of `literature/nonfree_tree_algebra_lecture.pdf`,
pages 13–14. Mathlib supplies the finite terms, formulas, quantifier-free predicate and
evaluation. A type is the set of quantifier-free formulas true at a tuple and its named
parameters. Slot names and parameter names are kept disjoint, even when their values agree.
-/

namespace Paper

universe u v w

/-- The quantifier-free formulas of Definition 3.6, page 13, using slot names `ι` and
parameter names `π`. Mathlib's `IsQF` excludes every quantifier constructor. Its primitive
falsum and implication encode the same finite Boolean tests as the source's and, or and not:
falsum is the negation of root equality, and implication is negation followed by disjunction.
Conversely, Mathlib provides the and, or and not encodings and their `IsQF` proofs.

The common tree language has only a root constant and unary restrictions, so its finite terms
are exactly a slot, parameter or root followed by finitely many restrictions. -/
abbrev Tree.QFFormula (ι : Type v) (π : Type w) : Type (max v w) :=
  {φ : Tree.language.Formula (ι ⊕ π) // φ.IsQF}

/-- The truth-record type of Definition 3.6, page 13, represented as a set of quantifier-free
formulas. Membership records truth and nonmembership records falsity. It depends only on the
slot and parameter name types, so records can be compared across trees. -/
abbrev Tree.QFType (ι : Type v) (π : Type w) : Type (max v w) :=
  Set (Tree.QFFormula ι π)

/-- The quantifier-free type with a specified interpretation of parameter names, as in
Definition 3.6, page 13. Slots are interpreted by `tuple` and parameter names by `params`.
Both interpretations may have repeated or coincident values. Equality of the resulting sets
means agreement on every quantifier-free formula with these same names. -/
def Tree.qftpWith {L : Set (Ordinal.{u})} {I : Tree L} {ι : Type v} {π : Type w}
    (params : π → I.Node) (tuple : ι → I.Node) : Tree.QFType ι π :=
  {φ | φ.val.Realize (Sum.elim tuple params)}

/-- The type `qftp(tuple/P)` over a set of named nodes from Definition 3.6, page 13.
Each member of `P` is a distinct parameter name interpreted by its underlying node. The
arbitrary index type `ι` includes the paper's ordinal index set of positions below `rho`. -/
def Tree.qftpOver {L : Set (Ordinal.{u})} {I : Tree L} {ι : Type v}
    (tuple : ι → I.Node) (P : Set I.Node) : Tree.QFType ι P :=
  Tree.qftpWith (fun p ↦ p.val) tuple

/-- The parameter-free type `qftp(tuple)` of Definition 3.6, page 13.
The syntax has no parameter names and is independent of the tree's carrier, so these records
can be compared for tuples with the same slot type in different trees. -/
def Tree.qftp {L : Set (Ordinal.{u})} {I : Tree L} {ι : Type v}
    (tuple : ι → I.Node) : Tree.QFType ι Empty :=
  Tree.qftpWith (fun p ↦ p.elim) tuple

/-- The finite-parameter-list convention used with Definition 3.6, pages 13–14.
The entries of `params` are named in order by `Fin params.length`, retaining separate names
for repeated entries while interpreting them by the same node. Thus the induced comparison
of tuples is the same as naming the set of entries. -/
def Tree.qftpOverList {L : Set (Ordinal.{u})} {I : Tree L} {ι : Type v}
    (tuple : ι → I.Node) (params : List I.Node) : Tree.QFType ι (Fin params.length) :=
  Tree.qftpWith params.get tuple

end Paper
