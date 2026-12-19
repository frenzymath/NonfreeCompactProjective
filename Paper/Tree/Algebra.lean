import Paper.Tree.Basic
import Paper.BooleanAlgebra.PresentationExistence

/-!
# The Boolean algebra of a tree

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 3.10, equations (1),
page 15, using the presentation construction after Definition 2.15, page 8.

Every node of the tree, including the root and finite nodes, is a generator symbol.
Only nodes of length `omega` impose equations. For each such branch and each natural
level, the first equation says that its generator lies below its zeroth restriction;
the second says that its meet with both other restriction generators is zero.
The existing Boolean presentation constructor supplies generation and unique extension
of every satisfying assignment. No extra equations or nontriviality assumption are added.
-/

namespace Paper

universe u

/-- Exactly the two families of defining equations of the tree algebra in Definition 3.10,
equations (1), page 15 of `literature/nonfree_tree_algebra_lecture.pdf`.

The condition `η.length = Ordinal.omega0` selects precisely the branch nodes, namely
`Lev_omega(I)`. The inequality in the first relation is encoded as `a ⊓ b = a`, as required
by Definition 2.15. The symbol type is the entire node type, including root and finite nodes.
-/
def Tree.algebraRelations {L : Set (Ordinal.{u})} (I : Tree L) :
    Set (BooleanEquation I.Node) :=
  {e | ∃ η : I.Node, η.length = Ordinal.omega0 ∧ ∃ i : ℕ,
    e = ⟨.inf (.symbol η) (.symbol (η.restrict i 0)), .symbol η⟩ ∨
      e = ⟨.inf (.inf (.symbol η) (.symbol (η.restrict i 1)))
        (.symbol (η.restrict i 2)), .bot⟩}

/-- The chosen presentation on all nodes of `I` with exactly the tree relations.

Source: Definition 3.10, page 15, and the construction after Definition 2.15, page 8 of
`literature/nonfree_tree_algebra_lecture.pdf`. This specializes the existing presentation
constructor; its universal property and existence proof are not assumed anew here.
-/
noncomputable def Tree.algebraData {L : Set (Ordinal.{u})} (I : Tree L) :
    BooleanPresentationData I.algebraRelations :=
  booleanPresentation I.algebraRelations

/-- The carrier `BA(I)` of the tree algebra from Definition 3.10, page 15 of
`literature/nonfree_tree_algebra_lecture.pdf`. Its Boolean structure and generators come
from `I.algebraData`, the presentation with exactly equations (1).
-/
abbrev Tree.Algebra {L : Set (Ordinal.{u})} (I : Tree L) : Type (u + 1) :=
  I.algebraData.Carrier

/-- The Boolean algebra structure of `BA(I)`, inherited from the presentation in
Definition 3.10, page 15 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/
noncomputable instance Tree.algebraBooleanAlgebra {L : Set (Ordinal.{u})} (I : Tree L) :
    BooleanAlgebra I.Algebra :=
  I.algebraData.booleanAlgebra

/-- The presentation of `BA(I)` in the sense of Definition 2.15, page 8, specialized to
Definition 3.10, page 15 of `literature/nonfree_tree_algebra_lecture.pdf`.

Its fields express satisfaction of the defining equations, generation, and unique
extension to every Boolean algebra in the carrier universe, including trivial ones.
The equality `I.algebraData.presentation_relations` identifies its relation set with
`I.algebraRelations`, so no further equations are imposed.
-/
noncomputable abbrev Tree.presentation {L : Set (Ordinal.{u})} (I : Tree L) :
    BooleanPresentation I.Node I.Algebra :=
  I.algebraData.presentation

/-- The distinguished generator `x_v` for every node `v` of `I`, as in Definition 3.10,
page 15 of `literature/nonfree_tree_algebra_lecture.pdf`. In particular the root is a
generator, with no equation identifying it with either Boolean constant.
-/
noncomputable abbrev Tree.generator {L : Set (Ordinal.{u})} (I : Tree L) :
    I.Node → I.Algebra :=
  I.presentation.generator

end Paper
