import Paper.BooleanAlgebra.PresentationTermRelabel

/-!
Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.15, p. 8.
The finite-input reduction also uses the convention of Lemma 2.10, p. 6.
-/

namespace Paper

universe u v w

/-- Renaming symbols commutes with evaluation. Source: Definition 2.15, p. 8.
Induct on the expression: a renamed symbol is evaluated at its new name, and each
Boolean operation is preserved by both recursions. -/
theorem BooleanTerm.eval_relabel {S : Type u} {T : Type v} {B : Type w}
    [BooleanAlgebra B] (t : BooleanTerm S) (f : S → T) (b : T → B) :
    (t.relabel f).eval b = t.eval (b ∘ f) := by
  induction t <;> simp_all [relabel, eval]

end Paper
