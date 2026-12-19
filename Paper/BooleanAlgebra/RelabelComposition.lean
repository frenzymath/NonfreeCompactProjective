import Paper.BooleanAlgebra.PresentationTermRelabel

/-!
Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.15, p. 8.
The finite-input reduction also uses the convention of Lemma 2.10, p. 6.
-/

namespace Paper

universe u v w

/-- Successive renamings compose. Source: Definition 2.15, p. 8.
The proof is structural induction on the finite Boolean expression; each constructor
commutes with renaming, and the symbol case is function composition. -/
theorem BooleanTerm.relabel_relabel {S : Type u} {T : Type v} {U : Type w}
    (t : BooleanTerm S) (f : S → T) (g : T → U) :
    (t.relabel f).relabel g = t.relabel (g ∘ f) := by
  induction t <;> simp_all [relabel]

end Paper
