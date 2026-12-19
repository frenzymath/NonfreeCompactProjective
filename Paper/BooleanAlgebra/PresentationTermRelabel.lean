import Paper.BooleanAlgebra.TermSyntax

/-!
Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.15, p. 8.
The finite-input reduction also uses the convention of Lemma 2.10, p. 6.
-/

namespace Paper

universe u v w

/-- Rename the symbols in the finite syntax of Definition 2.15, p. 8. -/
def BooleanTerm.relabel {S : Type u} {T : Type v} (f : S → T) :
    BooleanTerm S → BooleanTerm T
  | .symbol s => .symbol (f s)
  | .bot => .bot
  | .top => .top
  | .compl t => .compl (t.relabel f)
  | .inf t r => .inf (t.relabel f) (r.relabel f)
  | .sup t r => .sup (t.relabel f) (r.relabel f)

end Paper
