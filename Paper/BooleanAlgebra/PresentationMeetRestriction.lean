import Paper.BooleanAlgebra.IntervalTermEval

universe u v

namespace Paper

/-- Restricting every input to an element does not change a term on that element.

Source: the interval-homomorphism observation in Lemma 7.13, p. 51 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Both sides are the coercion of evaluation in BooleanInterval q.
The two restricted input lists there agree by idempotence of meet. -/
theorem BooleanTerm.eval_inf_restrict {S : Type v} {B : Type u} [BooleanAlgebra B]
    (t : BooleanTerm S) (b : S → B) (q : B) :
    t.eval b ⊓ q = t.eval (fun s ↦ b s ⊓ q) ⊓ q := by
  rw [← booleanInterval_term_eval_coe q b t,
    ← booleanInterval_term_eval_coe q (fun s ↦ b s ⊓ q) t]
  congr 2
  funext s
  apply Subtype.ext
  simp only [inf_right_idem]

end Paper
