import Paper.BooleanAlgebra.CodeRepresentation

/-!
# Reducing ordinary representations to zero tests

Source: the opening reduction in Proposition 7.14, printed p. 52 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.CodeRepresentation

universe u v w

/-- A representation is ordinary exactly when similar tuples transfer zero
tests for finite Boolean terms.

Source: Proposition 7.14, printed p. 52.
The forward implication compares a term with the bottom term. For the reverse
implication apply the zero test to `(p ∧ ¬q) ∨ (q ∧ ¬p)`, whose value is bottom
exactly when the values of `p` and `q` agree. Empty and repeated tuples require
no separate assumptions. -/
theorem isOrdinary_iff_zero_tests {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} {B : Type w} [BooleanAlgebra B]
    (code : Assignment I A B) :
    IsOrdinary code ↔
      ∀ {n : ℕ} (a b : Fin n → B),
        CodeTupleSimilarFin (fun i ↦ code (a i)) (fun i ↦ code (b i)) →
        ∀ t : FiniteBooleanTerm n, t.eval a = ⊥ ↔ t.eval b = ⊥ := by
  constructor
  · intro h n a b hsim t
    exact h a b hsim t .bot
  · intro h n a b hsim p q
    have hz := h a b hsim (.sup (.inf p (.compl q)) (.inf q (.compl p)))
    simpa only [BooleanTerm.eval, ← sdiff_eq, ← symmDiff_def, symmDiff_eq_bot] using hz

end Paper.CodeRepresentation
