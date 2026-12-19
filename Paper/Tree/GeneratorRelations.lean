import Paper.Tree.Algebra

/-!
# The defining relations on branch generators

Source: Definition 3.10, equations (1), page 15 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The two defining branch relations hold for the distinguished generators.

Source: Definition 3.10, equations (1), page 15 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Each displayed equation belongs to `I.algebraRelations`, with witnesses the given
branch and level. The presentation's generators satisfy these equations. Rewrite the
first equation `a ⊓ b = a` as `a ≤ b`.
-/
theorem Tree.generator_branch_relations {L : Set (Ordinal.{u})} (I : Tree L)
    (η : I.Node) (hη : η.length = Ordinal.omega0) (n : ℕ) :
    I.generator η ≤ I.generator (η.restrict n 0) ∧
      I.generator η ⊓ I.generator (η.restrict n 1) ⊓
        I.generator (η.restrict n 2) = ⊥ := by
  constructor
  · apply inf_eq_left.mp
    apply I.presentation.generator_satisfies
      (⟨.inf (.symbol η) (.symbol (η.restrict n 0)), .symbol η⟩ : BooleanEquation I.Node)
    rw [I.algebraData.presentation_relations]
    exact ⟨η, hη, n, Or.inl rfl⟩
  · apply I.presentation.generator_satisfies
      (⟨.inf (.inf (.symbol η) (.symbol (η.restrict n 1)))
        (.symbol (η.restrict n 2)), .bot⟩ : BooleanEquation I.Node)
    rw [I.algebraData.presentation_relations]
    exact ⟨η, hη, n, Or.inr rfl⟩

end Paper
