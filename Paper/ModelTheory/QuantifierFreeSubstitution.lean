import Mathlib.ModelTheory.Complexity

/-!
# Term substitution preserves quantifier-freeness

Source: the explicit Boolean and atomic constructors of
`Mathlib/ModelTheory/Complexity.lean` and substitution in
`Mathlib/ModelTheory/Syntax.lean`; used for Definition 3.6 and Lemma 4.14 of
`literature/nonfree_tree_algebra_lecture.pdf`, pages 13 and 29–30.
-/

namespace FirstOrder.Language.BoundedFormula

universe u v w w'

/-- Replacing free variables by terms introduces no quantifier.
Source: `IsQF` in `Mathlib/ModelTheory/Complexity.lean` and `subst` in
`Mathlib/ModelTheory/Syntax.lean`.

Proof: Induct on quantifier-freeness. Substitution leaves falsum unchanged, replaces
only the term arguments of atomic equality and relations, and commutes with implication.
Each resulting formula is therefore built by the same quantifier-free constructors. -/
theorem IsQF.subst {L : FirstOrder.Language.{u, v}} {α : Type w} {β : Type w'}
    {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (f : α → L.Term β) :
    (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact .falsum
  | of_isAtomic hφ =>
      cases hφ with
      | equal t t' => exact .of_isAtomic (.equal _ _)
      | rel r ts => exact .of_isAtomic (.rel _ _)
  | imp _ _ ih ih' => exact .imp ih ih'

end FirstOrder.Language.BoundedFormula
