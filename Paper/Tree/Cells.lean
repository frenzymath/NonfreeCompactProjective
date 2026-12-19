import Paper.Tree.Algebra
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Signed cells and forced sets in a tree algebra

Source: Definition 3.13, page 16 of `literature/nonfree_tree_algebra_lecture.pdf`.

A signed cell is the finite meet of the distinguished generators at positive nodes and the
complements of the generators at negative nodes. Its finite support records both sets. The
forced set contains the positive nodes and every zeroth restriction of every positive branch;
it is a set rather than a finset because all natural restriction levels are included.

The formulas are total on pairs of finsets. The paper uses them with `Disjoint P N`, so each
support node has exactly one sign. No nonzero-cell assertion is part of these definitions.
-/

namespace Paper

universe u

/-- The finite support `P ∪ N` of a signed cell, with positive sign on `P` and negative sign
on `N` when they are disjoint.

Source: Definition 3.13, p. 16 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/
noncomputable def Tree.cellSupport {L : Set (Ordinal.{u})} (I : Tree L)
    (P N : Finset I.Node) : Finset I.Node := by
  classical
  exact P ∪ N

/-- The cell `c(P,N)`: meet the generators on `P` and their complements on `N`.

Source: Definition 3.13, displayed formula on p. 16 of
`literature/nonfree_tree_algebra_lecture.pdf`. The intended arguments satisfy `Disjoint P N`.
Mathlib's `Finset.inf` supplies the empty-meet convention, so the empty cell is the unit.
-/
noncomputable def Tree.signedCell {L : Set (Ordinal.{u})} (I : Tree L)
    (P N : Finset I.Node) : I.Algebra :=
  (P.inf (fun v ↦ I.generator v)) ⊓ (N.inf (fun v ↦ (I.generator v)ᶜ))

/-- The forced set `T(P)`: the positive nodes and all zeroth restrictions of positive branches.

Source: Definition 3.13, displayed formula on p. 16 of
`literature/nonfree_tree_algebra_lecture.pdf`. The branch test is the same ordinal-length test
used in `Tree.algebraRelations`. Only positive branches contribute restrictions; a finite
positive node contributes just itself, and no finiteness condition is imposed on the result.
-/
def Tree.forcedSet {L : Set (Ordinal.{u})} (I : Tree L)
    (P : Finset I.Node) : Set I.Node :=
  (P : Set I.Node) ∪
    {v | ∃ η : I.Node, η ∈ P ∧ η.length = Ordinal.omega0 ∧ ∃ i : ℕ, v = η.restrict i 0}

end Paper
