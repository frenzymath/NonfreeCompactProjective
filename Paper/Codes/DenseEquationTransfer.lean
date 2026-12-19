import Paper.Codes.StageOrigin

/-!
# Boolean equations under dense-stage embeddings

Source: the embedding reduction of Proposition 7.14, printed p. 52, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v w x y

set_option backward.isDefEq.respectTransparency false

/-- Injective dense-stage maps preserve and reflect finite Boolean equations.
Source: the embedding reduction in Proposition 7.14, p. 52. Reduce equality
to vanishing of the symmetric difference and use the zero-test transport. -/
theorem InsertionChain.codeDenseMap_eval_eq_iff {F : TestFamily.{u}} (C : InsertionChain F)
    {α β : InsertionChainIndex F} (hαβ : α ≤ β) {ι : Type v}
    (a : ι → (C.stage α).dense) (t t' : BooleanTerm ι) :
    t.eval (fun i ↦ C.codeDenseMap hαβ (a i)) =
        t'.eval (fun i ↦ C.codeDenseMap hαβ (a i)) ↔ t.eval a = t'.eval a := by
  have h := C.codeDenseMap_eval_eq_bot_iff hαβ a
    (.sup (.inf t (.compl t')) (.inf t' (.compl t)))
  simpa only [BooleanTerm.eval, ← sdiff_eq, ← symmDiff_def, symmDiff_eq_bot] using h

end Paper
